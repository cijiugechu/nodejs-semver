use nodejs_semver::{Identifier, Range, Version};

#[test]
fn core_order_and_increment_cross_the_packing_limit() {
    let limit = (1_u64 << 21) - 1;
    let tuples = [
        [0, 0, limit],
        [0, 0, limit + 1],
        [0, 1, 0],
        [0, limit + 1, 0],
        [1, 0, 0],
        [limit, limit, limit],
        [limit + 1, 0, 0],
        [u64::MAX, u64::MAX, u64::MAX],
    ];
    for a in tuples {
        let version = Version::from((a[0], a[1], a[2]));
        assert_eq!([version.major(), version.minor(), version.patch()], a);
        for b in tuples {
            assert_eq!(version.cmp(&Version::from((b[0], b[1], b[2]))), a.cmp(&b));
        }
    }
    let v = Version::from((0, 0, limit));
    assert_eq!(
        v.inc("patch", None, None).unwrap(),
        (0, 0, limit + 1).into()
    );
    assert_eq!(v.patch(), limit);
}

#[test]
fn stable_membership_agrees_with_each_endpoint_comparison() {
    for bound in [
        "0.0.0",
        "1.2.3-rc",
        "1.2.3+build",
        "2097151.2097151.2097151",
        "2097152.0.0",
    ] {
        let endpoint = Version::parse(bound).unwrap();
        for input in [
            "0.0.0",
            "1.2.3",
            "1.2.4",
            "0.0.2097152",
            "2097151.2097151.2097151",
            "2097152.0.0",
        ] {
            let v = Version::parse(input).unwrap();
            for (op, expected) in [
                ("<", v < endpoint),
                ("<=", v <= endpoint),
                ("=", v == endpoint),
                (">=", v >= endpoint),
                (">", v > endpoint),
            ] {
                let range = Range::parse(format!("{op}{bound}")).unwrap();
                assert_eq!(range.satisfies(&v), expected, "{input} in {op}{bound}");
                assert_eq!(range.satisfies_with_prerelease(&v, true), expected);
            }
        }
    }
}

#[test]
fn parsed_metadata_survives_sharing_and_increment() {
    let tag = "a".repeat(40);
    let version = Version::parse(format!("1.2.3-{tag}.01+007")).unwrap();
    let clone = version.clone();
    assert_eq!(
        clone.inc("pre", None, None).unwrap().to_string(),
        format!("1.2.3-{tag}.2+7")
    );
    let parts = version.into_parts();
    assert_eq!(
        parts.pre_release,
        [Identifier::AlphaNumeric(tag), Identifier::Numeric(1)]
    );
    assert_eq!(parts.build, [Identifier::Numeric(7)]);
    assert_eq!(clone.into_parts(), parts);
}
