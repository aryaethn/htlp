//! Cross-check the Rust LHTLP against the independent Python oracle
//! (tools/lhtlp_oracle.py) on a fully pinned vector. Every input is fixed
//! (N, g, h, T, r, s), so both implementations must agree bit for bit. This
//! validates the gen formula and the slow solve against a second, independently
//! written implementation of MT19 Section 4.1.

use htlp::{solve, Puzzle, PublicParams};
use rug::Integer;

fn int(s: &str) -> Integer {
    Integer::parse(s).unwrap().into()
}

#[test]
fn matches_python_oracle_vector() {
    // Fixed instance emitted by the Python oracle (|N| = 256, T = 2^10).
    let n = int("85205580363475291287236817180925983261117937886966414396556082023108559487341");
    let g = int("274498604059098101269730716779553596609161444723841686569198867603439969821");
    let h = int("46790472790939535901196078876621422383504392304182212177801932949126179863736");
    let t: u64 = 1 << 10;
    let n2 = Integer::from(n.square_ref());
    let pp = PublicParams { t, n: n.clone(), n2: n2.clone(), g: g.clone(), h: h.clone() };

    // Pinned randomness and message.
    let r = int("1234567890123456789012345678901234567890");
    let s = Integer::from(31337);

    // Recompute the puzzle (u, v) exactly as PGen does, with fixed r.
    let u = g.clone().pow_mod(&r, &n).unwrap();
    let enc = (Integer::from(&s * &n) + 1u32) % &n2;
    let hr = h.clone().pow_mod(&Integer::from(&r * &n), &n2).unwrap();
    let v = (hr * enc) % &n2;

    // Expected (u, v) from the Python oracle.
    let want_u = int("19878416850756525887534033421460277782074181572647830846116198866171319353421");
    let want_v = int("3116172661442021435543776305032455952955880942795679019117226908534135645968503762435237639095842948460771699972374004444586692045906521142027974988149373");
    assert_eq!(u, want_u, "u mismatch vs oracle");
    assert_eq!(v, want_v, "v mismatch vs oracle");

    // The library slow solve must recover s.
    let z = Puzzle { u, v };
    assert_eq!(solve(&pp, &z), s, "solve did not recover the pinned message");
}
