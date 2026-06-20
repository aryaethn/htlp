//! Headless end-to-end tests of the full lock -> aggregate -> solve flow for
//! both demos (auction sum, vote tally), plus the progress callback contract.
//! Small modulus and T so the suite stays fast; correctness is independent of
//! the parameter sizes.

use htlp::{eval_sum_in_range, gen, gen_in_range, setup, solve, solve_with_progress};
use rug::Integer;

fn small_setup() -> htlp::PublicParams {
    // 512-bit modulus (256-bit safe primes), T = 256: round-trips in milliseconds.
    let (pp, _td) = setup(512, 1 << 8);
    pp
}

#[test]
fn auction_flow_reveals_only_the_total() {
    let pp = small_setup();
    let bound = Integer::from(1000);
    let bids = [120u32, 75, 200, 50, 95];
    let puzzles: Vec<_> = bids
        .iter()
        .map(|b| gen_in_range(&pp, &Integer::from(*b), &bound).unwrap())
        .collect();
    let combined = eval_sum_in_range(&pp, &puzzles, &bound).unwrap();
    let total = solve(&pp, &combined);
    let expected: u32 = bids.iter().sum();
    assert_eq!(total, Integer::from(expected));
}

#[test]
fn vote_flow_reveals_only_the_tally() {
    let pp = small_setup();
    let bound = Integer::from(2);
    let ballots = [1u32, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0];
    let puzzles: Vec<_> = ballots
        .iter()
        .map(|v| gen_in_range(&pp, &Integer::from(*v), &bound).unwrap())
        .collect();
    let combined = eval_sum_in_range(&pp, &puzzles, &bound).unwrap();
    let yes = solve(&pp, &combined);
    let expected_yes: u32 = ballots.iter().sum();
    assert_eq!(yes, Integer::from(expected_yes));
    // sanity: clear majority in this fixed ballot set
    assert!(expected_yes * 2 > ballots.len() as u32);
}

#[test]
fn progress_callback_is_monotonic_and_completes() {
    // The progress path must report non-decreasing counts, reach 100%, and
    // return exactly the same answer as plain solve.
    let pp = small_setup();
    let z = gen(&pp, &Integer::from(7));

    let mut last = 0u64;
    let mut reached_total = false;
    let recovered = solve_with_progress(&pp, &z, |done, total| {
        assert!(done >= last, "progress went backwards");
        assert!(done <= total, "progress exceeded total");
        last = done;
        if done == total {
            reached_total = true;
        }
    });

    assert!(reached_total, "progress never reported 100%");
    assert_eq!(recovered, Integer::from(7));
    assert_eq!(recovered, solve(&pp, &z), "progress path disagrees with solve");
}
