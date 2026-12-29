use indexmap::{indexmap, indexset};

#[test]
fn test_sort() {
    let m = indexmap! {
        1 => 2,
        7 => 1,
        2 => 2,
        3 => 3,
    };

    itertools::assert_equal(
        m.sorted_by(|_k1, v1, _k2, v2| v1.cmp(v2)),
        vec![(7, 1), (1, 2), (2, 2), (3, 3)],
    );
}

#[test]
fn test_sort_set() {
    let s = indexset! {
        1,
        7,
        2,
        3,
    };

    itertools::assert_equal(s.sorted_by(|v1, v2| v1.cmp(v2)), vec![1, 2, 3, 7]);
}

#[test]
fn test_splice_panic_keeps_tail() {
    use std::panic::{AssertUnwindSafe, catch_unwind};

    let mut map = indexmap! {
        0 => 'a',
        1 => 'b',
        2 => 'c',
        3 => 'd',
        4 => 'e',
    };

    let result = catch_unwind(AssertUnwindSafe(|| {
        let removed: Vec<_> = map
            .splice(
                1..3,
                [(9, 'x')]
                    .into_iter()
                    .chain(std::iter::from_fn(|| panic!("replacement panics"))),
            )
            .collect();
        assert_eq!(removed, [(1, 'b'), (2, 'c')]);
    }));

    assert!(result.is_err());
    // The replacement inserted before the panic and the tail after the
    // spliced range are both kept.
    itertools::assert_equal(map, [(0, 'a'), (9, 'x'), (3, 'd'), (4, 'e')]);
}
