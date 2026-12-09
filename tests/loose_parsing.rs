use nodejs_semver::{Identifier, MAX_LENGTH, MAX_SAFE_INTEGER, Range, SemverError, Version};
use serde::Deserialize;

#[derive(Deserialize)]
struct Case {
    input: String,
    version: Option<String>,
    range: Option<String>,
}

#[test]
fn matches_parser_fixtures() {
    let cases: Vec<Case> =
        serde_json::from_str(include_str!("fixtures/loose-parsing.json")).unwrap();
    for case in cases {
        assert_eq!(
            Version::parse(&case.input).ok().map(|v| v.to_string()),
            case.version,
            "version input: {:?}",
            case.input,
        );
        assert_eq!(
            Range::parse(&case.input).ok().map(|r| r.to_string()),
            case.range,
            "range input: {:?}",
            case.input,
        );
    }
}

#[test]
fn preserves_identifier_types_and_build_metadata() {
    let parts = Version::parse("1.2.3-01.18446744073709551616+0002.build")
        .unwrap()
        .into_parts();
    assert_eq!((parts.major, parts.minor, parts.patch), (1, 2, 3));
    assert_eq!(
        parts.pre_release,
        [
            Identifier::Numeric(1),
            Identifier::AlphaNumeric("18446744073709551616".into()),
        ],
    );
    assert_eq!(
        parts.build,
        [
            Identifier::Numeric(2),
            Identifier::AlphaNumeric("build".into())
        ],
    );
}

#[test]
fn preserves_range_bounds_and_prerelease_matching() {
    let range = Range::parse("foo >= 1.2.3-beta+build < 2.0.0").unwrap();
    for (version, expected) in [
        ("1.2.3-alpha", false),
        ("1.2.3-beta", true),
        ("1.2.3", true),
        ("1.2.4-beta", false),
        ("1.9.0", true),
        ("2.0.0", false),
    ] {
        assert_eq!(range.satisfies(&Version::parse(version).unwrap()), expected);
    }
    assert!(range.satisfies_with_prerelease(&Version::parse("1.2.4-beta").unwrap(), true));
}

#[test]
fn preserves_numeric_and_length_limits() {
    assert_eq!(MAX_SAFE_INTEGER, 9_007_199_254_740_991);
    for component in 0..3 {
        let mut at_limit = ["1".to_owned(), "2".to_owned(), "3".to_owned()];
        at_limit[component] = MAX_SAFE_INTEGER.to_string();
        let version = at_limit.join(".");
        assert!(
            Range::parse(&version)
                .unwrap()
                .satisfies(&Version::parse(&version).unwrap())
        );
        for value in [MAX_SAFE_INTEGER + 1, u64::MAX] {
            let mut parts = ["1".to_owned(), "2".to_owned(), "3".to_owned()];
            parts[component] = value.to_string();
            let version = parts.join(".");
            assert!(Version::parse(&version).is_err());
            assert!(Range::parse(&version).is_err());
        }
    }
    for range in [
        "^9007199254740991.0.0",
        "~1.9007199254740991.0",
        "^0.0.9007199254740991",
        "9007199254740991.x",
        "1 - 9007199254740991",
    ] {
        assert!(Range::parse(range).is_err(), "{range}");
    }
    let version = format!("1.2.3-{}", "a".repeat(MAX_LENGTH - 6));
    assert!(Version::parse(&version).is_ok());
    assert!(Version::parse(format!("{version}a")).is_err());
}

#[test]
fn parse_errors_support_standard_error_handling() {
    fn parse(input: &str) -> Result<Version, Box<dyn std::error::Error>> {
        Ok(input.parse()?)
    }
    let error = parse("not a version").unwrap_err();
    assert!(error.downcast_ref::<SemverError>().is_some());
    assert!(!error.to_string().is_empty());
    assert!("not a range".parse::<Range>().is_err());
}

#[test]
fn compound_ranges_keep_loose_only_tokens() {
    for (input, expected) in [
        ("^1.0.0 v1.2.3", "1.2.3"),
        (">=1.0.0 v1.2.3", "1.2.3"),
        ("^1.0.0 1.2.3beta", "1.2.3-beta"),
        ("foo ~1.x.3", ">=1.0.0 <2.0.0-0"),
    ] {
        assert_eq!(
            Range::parse(input).unwrap().to_string(),
            expected,
            "{input:?}"
        );
    }
}

#[test]
fn javascript_whitespace_is_handled_consistently() {
    for input in [
        "<v 1",
        "- 2.3.4",
        "1.2.3 foo",
        ">=1.2.3 <2.0.0",
        "~> 1.2",
        "1 - 2",
        "^1 || ^2",
    ] {
        let expected = Range::parse(input).unwrap();
        for padded in [
            format!(" {input}\n"),
            format!("\u{3000}{input}\u{A0}"),
            format!("\u{FEFF}{input}\t"),
        ] {
            assert_eq!(Range::parse(&padded).unwrap(), expected, "{padded:?}");
        }
    }

    for ws in [
        "\t", "\n", "\r", "\u{0B}", "\u{0C}", "\u{A0}", "\u{2003}", "\u{3000}", "\u{FEFF}",
    ] {
        assert!(Version::parse(format!("1.2.3{ws}x")).is_err());
        let range = |input: String| Range::parse(&input).map(|r| r.to_string());
        assert_eq!(
            range(format!(">=1.2.3{ws}<2.0.0")).unwrap(),
            ">=1.2.3 <2.0.0"
        );
        assert_eq!(
            range(format!("1.2.3{ws}||{ws}2.0.0")).unwrap(),
            "1.2.3||2.0.0"
        );
        assert_eq!(range(format!("foo{ws}1.2.3-beta")).unwrap(), "1.2.3-beta");
        for version in [
            format!("{ws}1.2.3"),
            format!("v{ws}1.2.3"),
            format!("{ws}v1.2.3{ws}"),
        ] {
            assert_eq!(Version::parse(&version).unwrap().to_string(), "1.2.3");
        }
    }
}

#[test]
fn near_or_separator_does_not_recurse() {
    for input in ["^|}", "~|}", ">|}", "1|}", "*|}"] {
        assert!(Range::parse(input).is_err());
    }
}

#[test]
fn contradictory_comparators_match_no_versions() {
    let versions =
        ["0.0.0-0", "1.0.0", "1.2.3", "2.5.0", "3.0.0"].map(|s| Version::parse(s).unwrap());
    let none = Range::parse("<0.0.0-0").unwrap();
    for input in [
        "<1.2.3 >2.0.0",
        ">=1.2.3 <1.2.3",
        "1.2.3 2.5.0",
        ">2.0.0 <1.2.3 >=1.0.0",
        "<1.2.3 >2.0.0 || >=1.2.3 <1.2.3",
        "foo || <1.2.3 >2.0.0 || bar",
    ] {
        let r = Range::parse(input).unwrap();
        assert_eq!(r, none, "{input}");
        assert_eq!(r.min_version(), None, "{input}");
        assert_eq!(r.max_satisfying(&versions), None, "{input}");
        assert!(
            versions
                .iter()
                .all(|v| !r.satisfies_with_prerelease(v, true)),
            "{input}"
        );
        assert_eq!(Range::parse(r.to_string()).unwrap(), r, "{input}");
    }
    for input in [
        "<1.2.3 >2.0.0 || 3.0.0",
        "3.0.0 || <1.2.3 >2.0.0",
        "1.2.3 2.5.0 foo\u{2003}1.0.0||3.0.0",
    ] {
        assert_eq!(
            Range::parse(input).unwrap(),
            Range::parse("3.0.0").unwrap(),
            "{input}"
        );
    }
    assert_eq!(Range::parse("<1.2.3 >2.0.0 ||").unwrap(), Range::any());
}

#[test]
fn empty_or_branches_match_any_stable_version() {
    let versions = ["1.2.3", "9.0.0", "10.0.0-beta"].map(|v| Version::parse(v).unwrap());
    for input in [
        "|| 1.2.3",
        "1.2.3 ||",
        "1.2.3 || || 2.3.4",
        ">=1 <2||",
        "1.2.3||\u{FEFF}||2.3.4",
        "10.0.0-beta ||",
        "foo 1.2.3 ||",
        "foo || || 1.2.3",
    ] {
        let range = Range::parse(input).unwrap();
        assert_eq!(range, Range::any(), "{input}");
        assert!(!range.satisfies(&versions[2]), "{input}");
        assert_eq!(
            range.max_satisfying(&versions),
            Some(&versions[1]),
            "{input}"
        );
    }

    for input in ["foo || 1.2.3", "1.2.3 || foo", "1.2.3 |||"] {
        assert_eq!(
            Range::parse(input).unwrap(),
            Range::parse("1.2.3").unwrap(),
            "{input}"
        );
    }
    assert!(Range::parse("foo || bar").is_err());
}

#[test]
fn wildcard_ranges_match_and_select_like_npm() {
    let versions: Vec<Version> = ["0.0.0", "1.2.3", "2.0.0", "3.0.0-beta"]
        .into_iter()
        .map(|s| s.parse().unwrap())
        .collect();
    for input in [
        "^x",
        "~X",
        "~>*",
        "* - X",
        "~* || 1.2.3",
        "3.0.0-beta || ^x",
    ] {
        let range = Range::parse(input).unwrap();
        assert_eq!(range, Range::any(), "{input}");
        assert_eq!(
            range.max_satisfying(&versions),
            Some(&versions[2]),
            "{input}"
        );
    }
    for input in ["1.x - x", "1.0.0 - *", "^x >=1.0.0", "~* >=1.0.0"] {
        let range = Range::parse(input).unwrap();
        assert!(!range.satisfies(&versions[0]), "{input}");
        assert!(range.satisfies(&versions[1]), "{input}");
        assert_eq!(
            range.max_satisfying(&versions),
            Some(&versions[2]),
            "{input}"
        );
    }
    // The wildcard leaves an explicit prerelease comparator in a conjunction intact.
    assert!(
        Range::parse("^x >=3.0.0-alpha")
            .unwrap()
            .satisfies(&versions[3])
    );
    assert!(
        Range::parse("* - 0.0.0-beta")
            .unwrap()
            .satisfies(&Version::parse("0.0.0-alpha").unwrap())
    );
}

#[test]
fn matches_wildcard_with_operator_in_loose_ranges() {
    for (range, expected) in [
        ("foo =*", true),
        ("foo <=x", true),
        ("foo >=*", true),
        ("foo >*", false),
        ("foo <2.1.1 <=x", true),
    ] {
        let parsed = Range::parse(range).expect(range);
        assert_eq!(
            parsed.satisfies(&Version::parse("1.2.3").unwrap()),
            expected,
            "{range}"
        );
    }
}
