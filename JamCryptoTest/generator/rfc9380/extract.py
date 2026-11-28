#!/usr/bin/env python3
"""Extract the RFC 9380 test vectors JamCrypto's BLS12-381 hash-to-curve is checked against.

Usage:  python3 -I extract.py rfc9380.txt OUT_DIR

Input: the RFC's text (https://www.rfc-editor.org/rfc/rfc9380.txt). Writes, one case per line,
fields separated by one space, octet strings in hex, `-` for the empty message:

* expand_message_xmd_sha256.txt  `msg len uniform_bytes` (Appendix K.1)
* h2c_bls12381g1.txt  `msg u0 u1 Q0.x Q0.y Q1.x Q1.y P.x P.y` (Appendix J.9.1)
* h2c_bls12381g2.txt  as G1, each F_{p^2} element `c0 c1` (Appendix J.10.1)

Field elements are big-endian hex, as printed in the RFC. Also checks the K.1 vectors against
Python's hashlib (an independent SHA-256).
"""
import hashlib
import re
import sys


def body(txt, start, end):
    s = txt[txt.rindex(start):txt.index(end, txt.rindex(start))]
    lines = [l for l in s.split("\n") if not re.match(r"^(Faz-Hernandez|RFC 9380)", l) and "\f" not in l]
    return lines


def cases(lines):
    """Groups `key = value` records (with continuation lines) into one dict per `msg`."""
    out, cur, key = [], None, None
    for l in lines:
        m = re.match(r"^\s+([A-Za-z_\[\]0-9.]+)\s*=\s*(.*)$", l)
        if m:
            key, val = m.group(1), m.group(2).strip()
            if key == "msg":
                cur = {}
                out.append(cur)
            if cur is not None:
                cur[key] = val
        elif cur is not None and key is not None and l.strip():
            cur[key] += l.strip()
    return out


def fp(v):
    return "%096x" % int(v.replace(" ", ""), 16)


def fp2(v):
    v = v.replace(" ", "")
    a, b = v.split("+I*")
    return fp(a) + " " + fp(b)


def msghex(m):
    return m.encode().hex() or "-"


def xmd(msg, dst, n):
    ell = -(-n // 32)
    dstp = dst + bytes([len(dst)])
    b0 = hashlib.sha256(bytes(64) + msg + n.to_bytes(2, "big") + b"\0" + dstp).digest()
    bs, prev = [], b""
    for i in range(1, ell + 1):
        x = b0 if i == 1 else bytes(a ^ b for a, b in zip(b0, prev))
        prev = hashlib.sha256(x + bytes([i]) + dstp).digest()
        bs.append(prev)
    return b"".join(bs)[:n]


def main():
    txt = open(sys.argv[1]).read()
    out = sys.argv[2]
    k1 = cases(body(txt, "K.1.  expand_message_xmd(SHA-256)", "K.2.  "))
    with open(f"{out}/expand_message_xmd_sha256.txt", "w") as f:
        for c in k1:
            n = int(c["len_in_bytes"], 16)
            ub = c["uniform_bytes"].replace(" ", "")
            assert xmd(c["msg"].encode(), b"QUUX-V01-CS02-with-expander-SHA256-128", n).hex() == ub
            f.write(f"{msghex(c['msg'])} {n} {ub}\n")
    keys = ["u[0]", "u[1]", "Q0.x", "Q0.y", "Q1.x", "Q1.y", "P.x", "P.y"]
    g1 = cases(body(txt, "J.9.1.  BLS12381G1_XMD:SHA-256_SSWU_RO_", "J.9.2.  "))
    with open(f"{out}/h2c_bls12381g1.txt", "w") as f:
        for c in g1:
            f.write(" ".join([msghex(c["msg"])] + [fp(c[k]) for k in keys]) + "\n")
    g2 = cases(body(txt, "J.10.1.  BLS12381G2_XMD:SHA-256_SSWU_RO_", "J.10.2.  "))
    with open(f"{out}/h2c_bls12381g2.txt", "w") as f:
        for c in g2:
            f.write(" ".join([msghex(c["msg"])] + [fp2(c[k]) for k in keys]) + "\n")
    print(f"K.1: {len(k1)}, J.9.1: {len(g1)}, J.10.1: {len(g2)}")


main()
