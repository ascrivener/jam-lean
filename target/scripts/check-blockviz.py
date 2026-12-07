#!/usr/bin/env python3
"""Check the shape of blockviz output (docs/blockviz.md), the format the page reads.

  check-blockviz.py OUT.json [--agrees | --disagrees]
      the fields and their types; with --agrees / --disagrees, also recorded.agrees
  check-blockviz.py --flip-post-root OUT.json TRACE.bin COPY.bin
      write a copy of the trace step with one bit of its post-state root flipped (located as the
      only occurrence of OUT.json's postStateRoot), for the disagreement test
"""
import json
import sys

STAGES = ["header", "time", "disputes", "safrole", "seal", "assurances", "guarantees",
          "accumulation", "history", "preimages", "authorizations", "statistics"]


def fail(msg):
    print(f"check-blockviz: {msg}", file=sys.stderr)
    sys.exit(1)


def need(obj, key, typ, where):
    if not isinstance(obj, dict) or key not in obj:
        fail(f"{where}: missing {key}")
    if typ is not None and not isinstance(obj[key], typ):
        fail(f"{where}.{key}: expected {typ}, got {type(obj[key]).__name__}")
    return obj[key]


def check(path, want):
    j = json.load(open(path, encoding="utf-8"))
    for k, t in [("format", str), ("id", str), ("label", str), ("source", dict), ("params", str),
                 ("block", dict), ("preStateRoot", str), ("result", str), ("recorded", dict),
                 ("stages", list), ("stateChanges", list), ("ancestors", int)]:
        need(j, k, t, path)
    if not j["format"].startswith("jam-lean blockviz"):
        fail(f"{path}: format {j['format']!r}")
    if j["result"] not in ("imported", "rejected"):
        fail(f"{path}: result {j['result']!r}")
    need(j["block"], "slot", int, "block")
    need(j["block"], "extrinsic", dict, "block")
    ids = []
    for i, s in enumerate(j["stages"]):
        w = f"stages[{i}]"
        ids.append(need(s, "id", str, w))
        need(s, "name", str, w)
        need(s, "summary", dict, w)
        st = need(s, "status", str, w)
        if st == "ok":
            need(s, "changes", list, w)
        elif st == "rejected":
            need(s, "error", str, w)
            if i != len(j["stages"]) - 1:
                fail(f"{w}: a rejected stage that is not the last")
        else:
            fail(f"{w}: status {st!r}")
    if ids != STAGES[:len(ids)] or not ids:
        fail(f"{path}: stages {ids}")
    if j["result"] == "imported":
        if len(ids) != len(STAGES) or not isinstance(j.get("postStateRoot"), str):
            fail(f"{path}: an imported block needs all stages and postStateRoot")
    else:
        if j["stages"][-1]["status"] != "rejected" or not isinstance(j.get("error"), dict):
            fail(f"{path}: a rejected block needs a rejected last stage and error")
    rec = j["recorded"]
    agrees = need(rec, "agrees", bool, "recorded")
    for k in ("recorded", "model"):
        need(need(rec, k, dict, "recorded"), "kind", str, f"recorded.{k}")
    # the accumulation statistics S(s) = (N(s), X(s), G(s)), GP v0.8.1 eq. 12.29
    for st in j["stages"]:
        if st["id"] == "accumulation":
            for x in need(st["summary"], "serviceStats", list, "accumulation.summary"):
                for k in ("service", "digests", "transfers", "gasUsed"):
                    need(x, k, int, "accumulation.summary.serviceStats[]")
    if "pvm" in j:
        pv = j["pvm"]
        for k, t in [("steps", list), ("lastSteps", list), ("totalSteps", int), ("gasUsed", int),
                     ("gasLimit", int), ("initialRegs", list), ("hostCalls", list),
                     ("gasChanges", int), ("gasSeries", list)]:
            need(pv, k, t, "pvm")
        # the gas series runs from (0, limit) to (total, limit - used), forward in steps, gas never rising
        gs = pv["gasSeries"]
        if not gs or gs[0] != [0, pv["gasLimit"]] or \
                gs[-1] != [pv["totalSteps"], pv["gasLimit"] - pv["gasUsed"]]:
            fail(f"{path}: pvm.gasSeries must start at [0, gasLimit] and end at [totalSteps, gasLimit - gasUsed]")
        if any(not (x[0] < y[0] and x[1] >= y[1]) for x, y in zip(gs, gs[1:])):
            fail(f"{path}: pvm.gasSeries must go forward in steps with gas never rising")
        last = -1
        for h in pv["hostCalls"]:
            for k, t in [("n", int), ("index", int), ("name", str), ("pc", int), ("gasBefore", int),
                         ("gasAfter", int), ("status", str)]:
                need(h, k, t, "pvm.hostCalls[]")
            if not (last < h["n"] < pv["totalSteps"]) or h["gasAfter"] > h["gasBefore"]:
                fail(f"{path}: pvm.hostCalls must be in step order, within the run, with gas never rising")
            last = h["n"]
    if want == "--agrees" and not agrees:
        fail(f"{path}: recorded.agrees is false: {json.dumps(rec)}")
    if want == "--disagrees" and agrees:
        fail(f"{path}: recorded.agrees is true")
    print(f"{path}: ok ({j['result']}, {len(ids)} stages, agrees={agrees}"
          f"{', pvm' if 'pvm' in j else ''})")


def flip(out, trace, copy):
    root = bytes.fromhex(json.load(open(out, encoding="utf-8"))["postStateRoot"][2:])
    b = open(trace, "rb").read()
    if b.count(root) != 1:
        fail(f"{trace}: the post-state root occurs {b.count(root)} times")
    i = b.index(root)
    open(copy, "wb").write(b[:i] + bytes([root[0] ^ 1]) + b[i + 1:])


if __name__ == "__main__":
    a = sys.argv[1:]
    if a and a[0] == "--flip-post-root" and len(a) == 4:
        flip(*a[1:])
    elif len(a) in (1, 2):
        check(a[0], a[1] if len(a) == 2 else None)
    else:
        fail(__doc__)
