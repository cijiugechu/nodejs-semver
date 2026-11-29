use crate::Version;
use crate::scan::{identifier_list_end, may_start_whitespace, skip_whitespace, version_core};

#[inline]
pub(crate) fn parse(input: &str) -> Option<Version> {
    let bytes = input.as_bytes();
    if let [
        a @ b'0'..=b'9',
        b'.',
        b @ b'0'..=b'9',
        b'.',
        c @ b'0'..=b'9',
    ] = bytes
    {
        return Some(Version::new_empty(
            u64::from(a - b'0'),
            u64::from(b - b'0'),
            u64::from(c - b'0'),
        ));
    }
    let mut i = usize::from(matches!(bytes.first(), Some(b'v' | b'V')));
    if bytes.get(i).copied().is_some_and(may_start_whitespace) {
        i = skip_whitespace(input, i);
    }

    let ([major, minor, patch], i) = version_core(bytes, i)?;
    let start = match bytes.get(i).copied() {
        None => return Some(Version::new_empty(major, minor, patch)),
        Some(b'-') => i + 1,
        Some(_) => i,
    };
    let end = if bytes.get(i) == Some(&b'+') {
        i
    } else {
        identifier_list_end(bytes, start)?
    };
    if bytes.get(end) == Some(&b'+') {
        if identifier_list_end(bytes, end + 1)? != bytes.len() {
            return None;
        }
    } else if end != bytes.len() {
        return None;
    }
    Some(Version::from_suffix(
        major,
        minor,
        patch,
        &input[start..],
        end - start,
    ))
}
