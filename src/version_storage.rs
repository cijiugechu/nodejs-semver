use smallvec::SmallVec;
use std::cmp::Ordering;
use std::fmt;
use std::sync::OnceLock;

use crate::{Identifiers, scan};

// Ordinary release tuples fit in a single word whose integer order is SemVer
// tuple order. Retain the complete u64 components for large parsed or constructed versions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum VersionCore {
    Packed(u64),
    Wide(Box<[u64; 3]>),
}

impl VersionCore {
    const BITS: u32 = 21;
    const MASK: u64 = (1 << Self::BITS) - 1;

    #[inline]
    pub(super) fn new(major: u64, minor: u64, patch: u64) -> Self {
        if (major | minor | patch) <= Self::MASK {
            Self::Packed(major << (2 * Self::BITS) | minor << Self::BITS | patch)
        } else {
            Self::Wide(Box::new([major, minor, patch]))
        }
    }

    #[inline]
    pub(super) fn components(&self) -> [u64; 3] {
        match self {
            Self::Packed(n) => [
                n >> (2 * Self::BITS),
                (n >> Self::BITS) & Self::MASK,
                n & Self::MASK,
            ],
            Self::Wide(tuple) => **tuple,
        }
    }

    #[inline]
    pub(super) fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Packed(a), Self::Packed(b)) => a.cmp(b),
            _ => self.components().cmp(&other.components()),
        }
    }
}

impl fmt::Display for VersionCore {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let [major, minor, patch] = self.components();
        if major < 10 && minor < 10 && patch < 10 {
            let bytes = [
                b'0' + major as u8,
                b'.',
                b'0' + minor as u8,
                b'.',
                b'0' + patch as u8,
            ];
            f.write_str(std::str::from_utf8(&bytes).expect("ASCII digits"))
        } else {
            write!(f, "{major}.{minor}.{patch}")
        }
    }
}

#[derive(Clone, Debug)]
pub(super) enum VersionMeta {
    Parts(MetadataParts),
    Parsed(ParsedSuffix),
}

impl Default for VersionMeta {
    fn default() -> Self {
        Self::Parts(MetadataParts::default())
    }
}

impl VersionMeta {
    pub(super) fn from_suffix(suffix: &str, pre_len: usize) -> Self {
        Self::Parsed(ParsedSuffix {
            text: SmallVec::from_slice(suffix.as_bytes()),
            pre_len,
            decoded: OnceLock::new(),
        })
    }

    pub(super) fn parts(&self) -> &MetadataParts {
        match self {
            Self::Parts(parts) => parts,
            Self::Parsed(raw) => raw.decoded.get_or_init(|| Box::new(raw.decode())),
        }
    }

    pub(super) fn parts_mut(&mut self) -> &mut MetadataParts {
        if let Self::Parsed(raw) = self {
            *self = Self::Parts(raw.take_parts());
        }
        match self {
            Self::Parts(parts) => parts,
            Self::Parsed(_) => unreachable!(),
        }
    }

    pub(super) fn into_parts(self) -> MetadataParts {
        match self {
            Self::Parts(parts) => parts,
            Self::Parsed(mut raw) => raw.take_parts(),
        }
    }

    #[inline]
    pub(super) fn is_prerelease(&self) -> bool {
        match self {
            Self::Parts(parts) => !parts.pre_release.is_empty(),
            Self::Parsed(raw) => raw.pre_len != 0,
        }
    }
}

impl fmt::Display for VersionMeta {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Self::Parsed(raw) = self {
            if let Some(text) = raw.canonical_text() {
                if raw.pre_len != 0 {
                    f.write_str("-")?;
                }
                return f.write_str(text);
            }
        }
        let parts = self.parts();
        for (mut separator, identifiers) in [("-", &parts.pre_release), ("+", &parts.build)] {
            for id in identifiers.as_slice() {
                f.write_str(separator)?;
                fmt::Display::fmt(id, f)?;
                separator = ".";
            }
        }
        Ok(())
    }
}

#[derive(Clone, Debug, Default)]
pub(super) struct MetadataParts {
    pub(super) build: Identifiers,
    pub(super) pre_release: Identifiers,
}

// The version scanner has validated the entire ASCII suffix. Most version
// comparisons only need the core tuple or the presence of a prerelease.
#[derive(Clone, Debug)]
pub(super) struct ParsedSuffix {
    text: SmallVec<[u8; 32]>,
    pre_len: usize,
    decoded: OnceLock<Box<MetadataParts>>,
}

impl ParsedSuffix {
    fn text(&self) -> &str {
        std::str::from_utf8(&self.text).expect("validated ASCII suffix")
    }

    // Most suffixes are already in display form. Leading-zero numbers that
    // fit in u64 use the same normalization as the public Identifier slice.
    fn canonical_text(&self) -> Option<&str> {
        let text = self.text();
        if text.as_bytes().contains(&b'0')
            && text
                .split(['.', '+'])
                .any(|id| id.len() > 1 && id.starts_with('0') && id.parse::<u64>().is_ok())
        {
            return None;
        }
        Some(text)
    }

    fn decode(&self) -> MetadataParts {
        let text = self.text();
        MetadataParts {
            pre_release: scan::decode_identifiers(&text[..self.pre_len]),
            build: scan::decode_identifiers(text.get(self.pre_len + 1..).unwrap_or("")),
        }
    }

    fn take_parts(&mut self) -> MetadataParts {
        self.decoded
            .take()
            .map_or_else(|| self.decode(), |parts| *parts)
    }
}
