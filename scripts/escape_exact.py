#!/usr/bin/env python3
"""Exact escape probability of ELVES's crash attack against GP v0.8.1's later tranches.

Not part of the proofs. Standard library only. Written for the security-claims review
(docs/security.md, tier 2, "The bound against ELVES Lemma 3"; note v0.8.1-A86), independently of
the review's own simulation (scripts/audit_escape_sim.py).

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
(announcers m, crashes so far c), with c strictly increasing: a dynamic programme over c computes
the escape probability exactly, up to floating point. `--mc N` adds a Monte Carlo run of the same
process (N trials at the peak beta).

Reproduce the figures in docs/security.md:

  python3 -I scripts/escape_exact.py              # a few seconds

prints, among other lines:

  maximum: 1.7324e-05 at beta = 36 (1/57724)
  beta= 30  alpha=311  escape=1.6491e-05
  beta= 40  alpha=301  escape=1.6909e-05
  the variant outside hmal (682 honest drawing every tranche, crashes unlimited): 9.4775e-05

With `--mc 30000000` (about a minute) it adds the Monte Carlo line

  Monte Carlo beta=36: 510/30000000 = 1.7000e-05 +- 7.5e-07

and it prints the Lemma 3 figures: s0 needed for 1/20001 at s_delta = 2 (32.69), 2.0137 (GP's rate, 32.11)
and 2.0794 (ELVES §9's instantiation, 29.71).
"""

import math
import random
import sys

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


def binom_pmf(n: int, p: float, kmax: int) -> list[float]:
    """P(Bin(n, p) = k) for k = 0..kmax (0 beyond n)."""
    out = [0.0] * (kmax + 1)
    if p <= 0.0:
        out[0] = 1.0
        return out
    if p >= 1.0:
        if n <= kmax:
            out[n] = 1.0
        return out
    out[0] = math.exp(n * math.log1p(-p))
    ratio = p / (1 - p)
    for k in range(min(n, kmax)):
        out[k + 1] = out[k] * (n - k) / (k + 1) * ratio
    return out


def escape(alpha: int, beta: int, keep_drawing: bool = False) -> float:
    """Exact probability that the attack escapes, with alpha static and beta crash corruptions.

    `keep_drawing`: crashed validators still draw in later tranches (as if replaced), the
    variant behind the earlier 9.6e-5 figure when beta is unbounded (600 stands for unbounded:
    the mass of longer chains is below floating-point resolution)."""
    h = V - alpha
    # mass[c][m]: probability that c honest validators have been crashed so far, the last
    # tranche had m announcers (all crashed), and the attack is still running.
    mass = [[0.0] * (beta + 1) for _ in range(beta + 1)]
    pmf0 = binom_pmf(h, 1 - eps0(), beta)
    esc = pmf0[0]
    for k in range(1, beta + 1):
        mass[k][k] = pmf0[k]
    pl = [p_later(m) for m in range(beta + 1)]
    for c in range(1, beta + 1):
        row = mass[c]
        n = h if keep_drawing else h - c  # honest validators still drawing
        kmax = beta - c
        out = [0.0] * (kmax + 1)
        for m in range(1, c + 1):
            if row[m] == 0.0:
                continue
            pmf = binom_pmf(n, pl[m], kmax)
            r = row[m]
            for k in range(kmax + 1):
                out[k] += r * pmf[k]
        esc += out[0]
        for k in range(1, kmax + 1):
            mass[c + k][k] += out[k]
    return esc


def monte_carlo(alpha: int, beta: int, runs: int, seed: int = 1) -> int:
    rng = random.Random(seed)
    h = V - alpha
    p0 = 1 - eps0()
    pl = [p_later(m) for m in range(beta + 1)]
    wins = 0
    for _ in range(runs):
        k = rng.binomialvariate(h, p0)
        used = 0
        while True:
            if k == 0:
                wins += 1
                break
            used += k
            if used > beta:
                break
            k = rng.binomialvariate(h - used, pl[k])
    return wins


def lemma3_s0(s_delta: float, gamma: float = 1 / 3, eps: float = 1 / 20001) -> tuple[float, float, float]:
    """ELVES Lemma 3: (q, F, s0 needed). q = exp(-lambda (1 - q)), lambda = (1 - gamma) s_delta;
    F = s_delta / ln(-lambda / W0(-lambda e^-lambda)) = s_delta / ln(1/q)."""
    lam = (1 - gamma) * s_delta
    q = 0.3
    for _ in range(10000):
        q = math.exp(-lam * (1 - q))
    f = s_delta / math.log(1 / q)
    return q, f, f * math.log(1 / eps)


def main() -> None:
    e = eps0()
    print(f"eps0(341) = {e:.6f}, 1 - eps0 = {1 - e:.6f}")
    print(f"pLater(1023,1) = {p_later(1):.6f}  (2/1023 = {2/1023:.6f}; rate s_delta = {p_later(1) * V:.4f})")
    q = lemma3_s0(2)[0]
    print(f"theorem's bound at x = 11/20: {(e + (1 - e) * 0.55) ** 682:.4e}; "
          f"(0.9707 + 0.0293*0.55)^682 = {(0.9707 + 0.0293 * 0.55) ** 682:.4e}; "
          f"at x* = {q:.4f}: {(e + (1 - e) * q) ** 682:.4e}")
    for sd in (2.0, p_later(1) * V, 2.0794):
        q, f, s0 = lemma3_s0(sd)
        print(f"Lemma 3 at s_delta = {sd:.4f}: q = {q:.4f}, F = {f:.4f}, s0 >= {s0:.2f} for 1/20001")
    print(f"GP's s0 = 1023 (1 - eps0) = {V * (1 - e):.2f}")
    print("\nalpha = 341 - beta (the adversary's best split):")
    best = (0.0, 0)
    for beta in list(range(0, 61)) + list(range(80, BUDGET + 1, 20)):
        esc = escape(BUDGET - beta, beta)
        print(f"  beta={beta:3d}  alpha={BUDGET - beta:3d}  escape={esc:.4e}")
        if esc > best[0]:
            best = (esc, beta)
    print(f"\nmaximum: {best[0]:.4e} at beta = {best[1]} (1/{1/best[0]:.0f})")
    print(f"ELVES's epsilon 1/20001 = {1/20001:.4e}")
    print("\nfewer static corruptions only lower it (beta = best):")
    for alpha in (0, 100, 200, BUDGET - best[1]):
        print(f"  alpha={alpha:3d} beta={best[1]}  escape={escape(alpha, best[1]):.4e}")
    print("\nthe variant outside hmal (682 honest drawing every tranche, crashes unlimited): "
          f"{escape(341, 600, keep_drawing=True):.4e}")
    if "--mc" in sys.argv:
        runs = int(sys.argv[sys.argv.index("--mc") + 1])
        w = monte_carlo(BUDGET - best[1], best[1], runs)
        se = (w / runs * (1 - w / runs) / runs) ** 0.5
        print(f"\nMonte Carlo beta={best[1]}: {w}/{runs} = {w/runs:.4e} +- {se:.1e}")


if __name__ == "__main__":
    main()
