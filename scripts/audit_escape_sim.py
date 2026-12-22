#!/usr/bin/env python3
"""Monte Carlo of the crash attack on GP v0.8.1 auditing (§17.3), full chain.

Companion to docs/audits/2026-12-22-security-claims-review.md (issue 1). Not part of any proof.
Standard library only; deterministic for a given --seed and --runs.

The setting is that of `audit_escape_adaptive_full` (proofs/AuditProofs/LaterTranches.lean):
V = 1023 validators, C = 341 cores, one bad report, alpha statically corrupted validators and at
most beta adaptive crashes, with alpha + beta <= 341.

The attack (ELVES, ePrint 2024/961, §6.3.3): crash every honest validator that announces an audit
of the bad report, right after it announces. A crashed auditor never judges, so it is a no-show.
The adversary wins when a tranche has no honest announcer while every earlier honest announcer
has been crashed. It loses as soon as the announcers of a tranche do not all fit in the crash
budget: one that is not crashed publishes a negative judgment. The attack has no other choice to
make (which is why one strategy is enough): an uncrashed honest announcer always blocks U(w).

One run:
  tranche 0   each of the `drawing` uncrashed honest validators announces with probability
              1 - eps0, eps0 = prod_{j<10} (1 - floor(2^32/(341-j))/2^32) (the proved bound on a
              miss; the modulo bias aside this is 10/341);
  tranche n   with m announcers in tranche n-1 (all crashed), each uncrashed honest validator
              announces with probability ceil(2^17 m / 1023) / 2^16, capped at 1 (eq.
              `latertranches`, F = 2, with every honest announcer a no-show).

Two modes:
  --mode budget     alpha = 341 - beta, so 682 + beta honest validators draw at tranche 0 and the
                    crashed ones stop drawing. This is the adversary the theorem is about.
  --mode unbudgeted 682 validators draw in every tranche and crashes are capped only at --cap
                    (default 341). This is ELVES Lemma 3's accounting ("the fraction of honest
                    parties remains above (1 - gamma) throughout the attack") and the accounting of
                    the theorem's bound; it needs alpha + beta > 341, so it is not an adversary
                    the theorem admits.

Reproduce the report's numbers (each line prints the escape frequency and the count):
  python3 -I scripts/audit_escape_sim.py --mode unbudgeted --runs 2000000 --seed 1
  python3 -I scripts/audit_escape_sim.py --mode budget --runs 2000000 --seed 1 \\
      --beta 5 10 15 20 30 40 60 100 171 341
"""
import argparse
import random
from fractions import Fraction

V, C, HONEST_MIN, F = 1023, 341, 682, 2


def eps0() -> float:
    m = 2 ** 32
    p = Fraction(1)
    for j in range(10):
        p *= Fraction(m - m // (C - j), m)
    return float(p)


def p_later(m: int) -> float:
    """|{u < 65536 : V u < 65536 F m}| / 65536."""
    return min(65536, -(-65536 * F * m // V)) / 65536


def escapes(rng: random.Random, runs: int, drawing0: int, budget: int, shrink: bool) -> int:
    p0 = 1 - eps0()
    wins = 0
    for _ in range(runs):
        drawing, crashed = drawing0, 0
        m = rng.binomialvariate(drawing, p0)
        while True:
            if m == 0:
                wins += 1
                break
            crashed += m
            if crashed > budget:
                break
            if shrink:
                drawing -= m
            m = rng.binomialvariate(drawing, p_later(m))
    return wins


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--mode", choices=["budget", "unbudgeted"], required=True)
    ap.add_argument("--runs", type=int, default=2_000_000)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--beta", type=int, nargs="*", default=[30])
    ap.add_argument("--cap", type=int, default=341)
    a = ap.parse_args()
    if a.mode == "unbudgeted":
        w = escapes(random.Random(a.seed), a.runs, HONEST_MIN, a.cap, shrink=False)
        print(f"unbudgeted drawing=682 cap={a.cap} runs={a.runs} seed={a.seed}: "
              f"{w / a.runs:.3e} ({w} escapes)")
        return
    for beta in a.beta:
        if not 0 <= beta <= V - HONEST_MIN:
            raise SystemExit(f"beta must be in [0, {V - HONEST_MIN}]")
        w = escapes(random.Random(a.seed), a.runs, HONEST_MIN + beta, beta, shrink=True)
        print(f"budget alpha={V - HONEST_MIN - beta} beta={beta} honest={HONEST_MIN + beta} "
              f"runs={a.runs} seed={a.seed}: {w / a.runs:.3e} ({w} escapes)")


if __name__ == "__main__":
    main()
