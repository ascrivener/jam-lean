#!/usr/bin/env python3
"""Exact escape probability of ELVES's crash attack against GP v0.8.1's later tranches.

Not part of the proofs. Written for the security-claims review (docs/security.md, "The bound
against ELVES Lemma 3"; docs/upstream-candidates.md, v0.8.1-A86), independently of the reviewer's
own simulation (scripts/audit_escape_sim.py).

The attack (ELVES §6.3.3, pp. 13-14), within the budget of `audit_escape_adaptive`: of V = 1023
validators, alpha are statically corrupt and never audit, and the adversary may crash up to beta
of the H = V - alpha honest ones, alpha + beta <= 341 (`hmal`). It crashes every honest validator
right after it announces for the bad report w. It wins (w counts as audited, eq. `U`) when some
tranche has no honest announcer while every earlier honest announcer has been crashed; it loses
once an honest announcer cannot be crashed (the budget is spent), since that auditor's negative
judgment arrives (`hV2`).

* Tranche 0 (eq. `initialaudit`): each honest validator selects w independently with probability
  1 - eps0(341), eps0 = prod_{j<10} (1 - floor(2^32/(341-j))/2^32) (`eps0`), the idealised draw.
* Tranche n >= 1 (eq. `latertranches`): each honest validator not yet crashed is selected
  independently with probability pLater(1023, m) = #{u < 65536 : 1023 u < 65536 * 2 * m} / 65536,
  where m is the number of tranche n-1 announcers (all crashed, so all no-shows).

The crashed set only grows and each announcer costs one unit, so the state after a tranche is
(announcers m, crashes so far c), c strictly increasing: a dynamic programme over c computes the
escape probability exactly (up to floating point). `--mc N` adds a Monte Carlo check of the same
process.

Usage: python3 scripts/escape_exact.py [--mc N]
"""

import sys

import numpy as np
from scipy.stats import binom

V = 1023
C = 341
BUDGET = V // 3  # alpha + beta <= 341 (hmal: 3 (alpha + beta) <= V)


def eps0(c: int = C) -> float:
    e = 1.0
    for j in range(min(10, c)):
        e *= 1 - (2**32 // (c - j)) / 2**32
    return e


def p_later(m: int) -> float:
    if m <= 0:
        return 0.0
    # 1023 u < 131072 m  <=>  u < ceil(131072 m / 1023)
    return min(65536, -(-131072 * m // V)) / 65536


def escape(alpha: int, beta: int, keep_drawing: bool = False) -> float:
    """Exact probability that the attack escapes, with alpha static and beta crash corruptions.

    `keep_drawing`: crashed validators still draw in later tranches (as if replaced), the
    variant behind the earlier 9.6e-5 figure when beta is unbounded."""
    h = V - alpha
    p0 = 1 - eps0()
    # mass[c][m]: probability that c honest validators have been crashed so far, the last
    # tranche had m announcers (all crashed), and the attack is still running.
    mass = np.zeros((beta + 1, beta + 1))
    k = np.arange(beta + 1)
    pmf0 = binom.pmf(k, h, p0)
    esc = pmf0[0]
    mass[k[1:], k[1:]] = pmf0[1:]
    pl = np.array([p_later(m) for m in range(beta + 1)])
    for c in range(1, beta + 1):
        row = mass[c, : c + 1]
        if not row.any():
            continue
        n = h if keep_drawing else h - c  # honest validators still drawing
        ks = np.arange(beta - c + 1)
        # pmf[m, k] = P(k announcers | m no-shows)
        pmf = binom.pmf(ks[None, :], n, pl[: c + 1, None])
        out = row @ pmf
        esc += out[0]
        for kk in range(1, beta - c + 1):
            mass[c + kk, kk] += out[kk]
    return float(esc)


def monte_carlo(alpha: int, beta: int, runs: int, seed: int = 1) -> tuple[int, int]:
    rng = np.random.default_rng(seed)
    h = V - alpha
    p0 = 1 - eps0()
    wins = 0
    batch = 1_000_000
    done = 0
    while done < runs:
        b = min(batch, runs - done)
        k = rng.binomial(h, p0, size=b)
        used = np.zeros(b, dtype=np.int64)
        alive = np.ones(b, dtype=bool)
        while alive.any():
            win = alive & (k == 0)
            wins += int(win.sum())
            alive &= ~win
            used = np.where(alive, used + k, used)
            alive &= used <= beta
            if not alive.any():
                break
            idx = np.nonzero(alive)[0]
            p = np.array([p_later(int(m)) for m in range(beta + 1)])[k[idx]]
            k[idx] = rng.binomial(h - used[idx], p)
        done += b
    return wins, runs


def main() -> None:
    print(f"eps0(341) = {eps0():.6f}, 1 - eps0 = {1 - eps0():.6f}")
    print(f"pLater(1023,1) = {p_later(1):.6f}  (2/1023 = {2/1023:.6f})")
    print("\nalpha = 341 - beta (the adversary's best split):")
    best = (0.0, None)
    rows = []
    for beta in range(0, BUDGET + 1):
        e = escape(BUDGET - beta, beta)
        rows.append((beta, e))
        if e > best[0]:
            best = (e, beta)
    for beta, e in rows:
        if beta <= 60 or beta % 20 == 0:
            print(f"  beta={beta:3d}  alpha={BUDGET - beta:3d}  escape={e:.4e}")
    print(f"\nmaximum: {best[0]:.4e} at beta = {best[1]} (1/{1/best[0]:.0f})")
    print(f"ELVES's epsilon 1/20001 = {1/20001:.4e}")
    print("\nfewer static corruptions only lower it (beta = best):")
    for alpha in (0, 100, 200, BUDGET - best[1]):
        print(f"  alpha={alpha:3d} beta={best[1]}  escape={escape(alpha, best[1]):.4e}")
    print("\nthe variant outside hmal (682 honest drawing every tranche, crashes unlimited):")
    print(f"  escape={escape(341, 2000, keep_drawing=True):.4e}")
    if "--mc" in sys.argv:
        runs = int(sys.argv[sys.argv.index("--mc") + 1])
        for beta in (best[1],):
            w, r = monte_carlo(BUDGET - beta, beta, runs)
            se = (w / r * (1 - w / r) / r) ** 0.5
            print(f"\nMonte Carlo beta={beta}: {w}/{r} = {w/r:.4e} +- {se:.1e}")


if __name__ == "__main__":
    main()
