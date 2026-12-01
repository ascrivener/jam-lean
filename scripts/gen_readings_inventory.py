#!/usr/bin/env python3
"""Generate docs/vectors/readings-inventory.md: one row per upstream candidate, reading and
recorded deviation, with whether (and how) a test vector can pin jam-lean's behaviour on it.

The candidate list is extracted automatically, so nothing is missed:
  * every row of every table in docs/upstream-candidates.md (numbered notes, v0.8.1-A…, the
    Draft 35 and bootstrap-binary tables), and the bullets that carry an id;
  * every numbered note of the README's "Notes on the paper and the vectors";
  * every comment in JAM/ and PVM/ whose text matches a reading phrase ("reading", "the paper does
    not …", "undefined", "deviat…", "we read", "note N", "v0.8.1-AN", …). A comment block that
    names a note id is attached to that note; any other hit is a code candidate of its own.
  * every v0.8.1-A number up to the highest one used, so a number with no text is listed too.

Every row must have a status (CLAUDE.md, "Every reading gets a vector"): a vector under
vectors/readings/, a recorded reason why none is possible (v "no" or "covered" with "why"), or,
until the backlog is built, "pending": "chunk N" (optionally ", <what it waits on>"). --check (run by CI's model job) fails otherwise,
so no new reading can land without one.

The hand-written part is docs/vectors/readings-classification.json, keyed by id: whether the item
is vectorisable, the format, the input that separates the readings, jam-lean's output and the
other reading's, and the effort. Every id lists its vectors under vectors/readings/ if any exist.

  python3 scripts/gen_readings_inventory.py          # write the inventory
  python3 scripts/gen_readings_inventory.py --check  # fail if any candidate is unclassified,
                                                     # a classification is stale, or the
                                                     # inventory's rows are out of date
"""

import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CANDIDATES = ROOT / "docs" / "upstream-candidates.md"
README = ROOT / "README.md"
CLASSIFICATION = ROOT / "docs" / "vectors" / "readings-classification.json"
OUT = ROOT / "docs" / "vectors" / "readings-inventory.md"
VECTORS = ROOT / "vectors" / "readings"

# Phrases that mark a reading, a gap or a deviation in a comment.
PHRASE = re.compile(
    r"\breadings?\b|\bReading:|doesn't say|does not say|the paper (does not|doesn't|names no|leaves|"
    r"is silent|gives no|orders none)|undefined|not defined|not specified|unspecified|deviat|"
    r"\bwe read\b|the model reads|\b(is|are) read as\b|evident intent|literal(ly)? read|"
    r"\bnote [0-9]+\b|v0\.8\.1-A[0-9]+|upstream (candidate|note)",
    re.IGNORECASE)
# Uses of "reading" that mean reading data, not reading the paper.
NOISE = re.compile(
    r"[Rr]eading (octet|bit|back|a |after|the low|the full|each|U and|the stretch|the code|the "
    r"buffer|it\b|and writing)|affine reading|of reading|reading a$|reading the buffer|"
    r"second reading of the paper")
BLK = {"yes": "yes", "order": "no: order", "below": "no: below block"}
ID_REF = re.compile(r"v0\.8\.1-A([0-9]+)|\b(?:[Nn]ote|upstream note|upstream candidate|"
                    r"[Nn]otes on the paper and the vectors\", note) ([0-9]+)\b")


def norm_id(cell):
    """The inventory id of a table's first cell: N<n> for numbered notes, A<n> for v0.8.1-A<n>."""
    cell = cell.strip().strip("*")
    m = re.fullmatch(r"v0\.8\.1-A([0-9]+)", cell)
    if m:
        return f"A{m.group(1)}"
    m = re.match(r"([0-9]+)\b", cell)
    if m:
        return f"N{m.group(1)}"
    return None


def candidates_rows():
    """(id, source, text) for every table row and id-carrying bullet of upstream-candidates.md."""
    out = []
    section = ""
    header = []
    table_no = {}
    lines = CANDIDATES.read_text().splitlines()
    for ln, line in enumerate(lines, 1):
        if line.startswith("## "):
            section = line[3:].strip()
            continue
        if line.startswith("|") and not re.match(r"\|\s*-", line):
            cells = [c.strip() for c in re.split(r"(?<!\\)\|", line.strip().strip("|"))]
            if cells[0] in ("Note", "Where"):
                header = cells
                continue
            iid = norm_id(cells[0])
            if section.startswith("Bootstrap service binary"):
                table_no["BS"] = table_no.get("BS", 0) + 1
                iid = f"BS{table_no['BS']}"
            elif section.startswith("Bandersnatch VRF-AD"):
                table_no["D35"] = table_no.get("D35", 0) + 1
                iid = f"D35-{table_no['D35']}"
            if iid is None:
                raise SystemExit(f"{CANDIDATES.name}:{ln}: no id in row: {line[:80]}")
            col = next((k for k, h in enumerate(header) if h in ("Finding", "Resolution", "Detail",
                                                                  "Missing case", "Prose")), -1)
            out.append((iid, f"upstream-candidates.md:{ln} ({section})", cells[col]))
        elif line.startswith("- **Note"):
            m = re.search(r"v0\.8\.1-A([0-9]+)", line)
            if m:
                out.append((f"A{m.group(1)}", f"upstream-candidates.md:{ln} ({section})", line[2:]))
    return out


def readme_notes():
    """(id, source, text) for every numbered note of the README's notes section."""
    lines = README.read_text().splitlines()
    start = next(i for i, l in enumerate(lines) if l.startswith("## Notes on the paper and the vectors"))
    end = next(i for i in range(start + 1, len(lines)) if lines[i].startswith("## "))
    out = []
    for i in range(start, end):
        m = re.match(r"([0-9]+)\. (.*)", lines[i])
        if m:
            out.append((f"N{m.group(1)}", f"README.md:{i + 1}", m.group(2)))
    return out


def comment_blocks(path):
    """(first line, text) of each comment in a Lean file: block comments /- … -/ (nested) and runs
    of line comments."""
    text = path.read_text()
    blocks = []
    i, n, line = 0, len(text), 1
    while i < n:
        if text.startswith("/-", i):
            depth, j, start_line = 0, i, line
            while j < n:
                if text.startswith("/-", j):
                    depth += 1
                    j += 2
                elif text.startswith("-/", j):
                    depth -= 1
                    j += 2
                    if depth == 0:
                        break
                else:
                    j += 1
            body = text[i:j]
            blocks.append((start_line, body))
            line += body.count("\n")
            i = j
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            blocks.append((line, text[i:j]))
            i = j
        elif text.startswith('"', i):
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            line += text[i:j + 1].count("\n")
            i = j + 1
        else:
            if text[i] == "\n":
                line += 1
            i += 1
    return blocks


def code_hits():
    """(key, file:line, line text, ids named in the block) for every reading phrase in a comment
    under JAM/ and PVM/. The key is stable under line moves: file#hash of the stripped line."""
    out = []
    for top in ("JAM", "PVM"):
        for path in sorted((ROOT / top).rglob("*.lean")):
            rel = path.relative_to(ROOT).as_posix()
            for start, body in comment_blocks(path):
                ids = set()
                for m in ID_REF.finditer(body):
                    ids.add(f"A{m.group(1)}" if m.group(1) else f"N{m.group(2)}")
                for k, l in enumerate(body.splitlines()):
                    if PHRASE.search(l) and not NOISE.search(l):
                        s = " ".join(l.split())
                        key = f"C:{rel}#{hashlib.sha1(s.encode()).hexdigest()[:6]}"
                        out.append((key, f"{rel}:{start + k}", s, sorted(ids)))
    return out


def file_stem(iid):
    """The file stem of an item's vectors: the id itself, except that a code candidate's
    `C:<file>#<hash>` becomes `C-<file with / and . as ->-<hash>` (e.g. C-PVM-Blob-lean-fd03d9)."""
    return re.sub(r"[:/.#]", "-", iid) if iid.startswith("C:") else iid


def vectors_for(iid):
    if not VECTORS.exists():
        return []
    st = file_stem(iid)
    match = lambda n: n == st or n.startswith(st + "-") or n.startswith(st + "_")
    files = [p.relative_to(ROOT).as_posix() for p in VECTORS.rglob("*.json") if match(p.stem)]
    # Block-import sessions and traces are directories: vectors/readings/{session,trace}/<id>/.
    dirs = [p.relative_to(ROOT).as_posix() + "/" for sub in ("session", "trace")
            if (VECTORS / sub).exists() for p in (VECTORS / sub).iterdir()
            if p.is_dir() and match(p.name)]
    return sorted(files + dirs)


def esc(s):
    return str(s).replace("|", "\\|").replace("\n", " ")


def short(s, n=170):
    s = " ".join(re.sub(r"\*\*|`", "", s).replace("\\|", "|").split())
    return s if len(s) <= n else s[: n - 1].rstrip() + "…"


def main():
    check = "--check" in sys.argv
    cls = json.loads(CLASSIFICATION.read_text())
    items = {}  # id -> {"sources": [...], "text": first text}

    def add(iid, src, text):
        it = items.setdefault(iid, {"sources": [], "text": text})
        it["sources"].append(src)

    for iid, src, text in readme_notes():
        add(iid, src, text)
    for iid, src, text in candidates_rows():
        add(iid, src, text)
    top_a = max(int(i[1:]) for i in items if re.fullmatch(r"A[0-9]+", i))
    for k in range(1, top_a + 1):
        if f"A{k}" not in items:
            add(f"A{k}", "(no text in the repository)", "")
    code_only = {}
    for key, src, text, ids in code_hits():
        known = [i for i in ids if i in items]
        if known:
            for i in known:
                if src not in items[i]["sources"]:
                    items[i]["sources"].append(src)
        else:
            code_only.setdefault(key, (src, text))

    # Code candidates: classified either as a reading of their own, as the same item as a note
    # ("same_as"), or as not a reading ("noise").
    problems = []
    for key, (src, text) in code_only.items():
        c = cls.get(key)
        if c is None:
            problems.append(f"unclassified code candidate {key} ({src}): {text}")
            continue
        if "same_as" in c:
            items[c["same_as"]]["sources"].append(src)
        elif c.get("noise"):
            continue
        else:
            items[key] = {"sources": [src], "text": text}
    for iid in items:
        if iid not in cls:
            problems.append(f"unclassified item {iid} ({items[iid]['sources'][0]})")
    for k in cls:
        if k.startswith("_"):
            continue
        if k not in items and k not in code_only:
            problems.append(f"classification for {k}, which is no longer a candidate")

    def order(iid):
        m = re.fullmatch(r"([A-Z]+)(?:-?)([0-9]+)([a-z]?)", iid)
        rank = {"N": 0, "A": 1, "D": 2, "BS": 3}
        if m:
            return (rank.get(m.group(1), 4), int(m.group(2)), m.group(3))
        return (5, 0, iid)

    rows = []
    counts = {}
    statuses = {}
    blkc = {}
    for iid in sorted(items, key=order):
        c = cls.get(iid, {})
        for sub in c.get("parts", [None]):
            cc = dict(c)
            rid = iid
            if sub is not None:
                cc.update(sub)
                rid = f"{iid}{sub['part']}"
            v = cc.get("v", "?")
            fmt = cc.get("fmt", "")
            eff = cc.get("eff", "")
            counts.setdefault(v, {}).setdefault(fmt or "—", {}).setdefault(eff or "—", 0)
            counts[v][fmt or "—"][eff or "—"] += 1
            vecs = vectors_for(rid)
            srcs = items[iid]["sources"]
            src = srcs[0] + (f" (+{len(srcs) - 1} more)" if len(srcs) > 1 else "")
            vect = v if v != "no" else f"no: {cc.get('why', '')}"
            if v not in ("yes", "no"):
                vect = f"{v}: {cc.get('why', '')}"
            # CLAUDE.md "Every reading gets a vector": a vector, a recorded reason, or (while the
            # backlog is built) "pending (chunk N)".
            if vecs:
                status = "vector"
            elif v in ("no", "covered") and cc.get("why"):
                status = "reason"
            elif v == "yes" and re.fullmatch(r"chunk [0-9]+(, [a-zA-Z0-9 -]+)?", cc.get("pending", "")):
                status = f"pending ({cc['pending']})"
            else:
                status = "MISSING"
                problems.append(f"{rid}: no vector, no reason and no pending chunk")
            # Block-observable? (CLAUDE.md, "Every reading gets a vector" → Format): a trace
            # wherever a block can tell the readings apart.
            blk = cc.get("blk", "")
            if v == "yes" and blk not in BLK:
                problems.append(f"{rid}: v yes needs blk: yes | order | below")
            blkt = BLK.get(blk, "—") if v == "yes" else "—"
            if v == "yes":
                blkc[blk] = blkc.get(blk, 0) + 1
            statuses[status.split(" (")[0]] = statuses.get(status.split(" (")[0], 0) + 1
            rows.append("| " + " | ".join(esc(x) for x in [
                rid, src, cc.get("sum") or short(items[iid]["text"]), vect, blkt, fmt,
                cc.get("input", ""),
                (f"jam-lean: {cc['out']}" if cc.get("out") else "") +
                (f"; other: {cc['alt']}" if cc.get("alt") else ""),
                eff, status, ", ".join(f"`{x}`" for x in vecs)]) + " |")

    lines = [
        "# Readings inventory",
        "",
        "Generated by `scripts/gen_readings_inventory.py` from `docs/upstream-candidates.md`, the README's",
        "\"Notes on the paper and the vectors\" and the comments under `JAM/` and `PVM/`, with the",
        "classification in `docs/vectors/readings-classification.json`. Do not edit by hand: edit the",
        "classification and rerun the script (`--check`, run in CI, fails if a candidate is unclassified",
        "or has no status: a vector, a reason why none is possible, or `pending (chunk N)`, optionally with what it waits on).",
        "",
        "One row per upstream candidate, reading and recorded deviation. *Vectorisable* says whether a",
        "test vector can pin jam-lean's behaviour on exactly the input where the readings differ;",
        "`covered` means an existing davxy or koute vector already does. *Format* is the davxy",
        "jam-test-vectors format (or the koute `pvm` format) the vector would use. Built vectors are",
        "in `vectors/readings/<format>/<id>.json` (see `vectors/readings/README.md`).",
        "",
        "*Block-observable?* (vectorisable rows) says whether a block-import trace can tell the",
        "readings apart: `yes` means the vector is a trace in the conformance fuzzer's session format;",
        "`no: order` means both readings reject the block and differ only in the error or the order of",
        "checks, which the state root cannot show; `no: below block` means behaviour no block reaches",
        "cheaply (e.g. one PVM instruction). Those two use an STF, PVM or codec vector.",
        "",
        "## Counts",
        "",
        "| Vectorisable | Format | S | M | L | — |",
        "|---|---|---|---|---|---|",
    ]
    for v in sorted(counts):
        for fmt in sorted(counts[v]):
            e = counts[v][fmt]
            lines.append(f"| {v} | {fmt} | {e.get('S', 0)} | {e.get('M', 0)} | {e.get('L', 0)} | {e.get('—', 0)} |")
    total = sum(sum(e.values()) for f in counts.values() for e in f.values())
    lines += ["", f"{total} rows. Status (CLAUDE.md, \"Every reading gets a vector\"): " +
              ", ".join(f"{k} {statuses[k]}" for k in sorted(statuses)) + ". Block-observable: " +
              ", ".join(f"{BLK[k]} {blkc[k]}" for k in BLK if k in blkc) + ".", "", "## Items", "",
              "| Id | Source | Summary | Vectorisable? | Block-observable? | Format | Input that separates the readings | Expected output | Effort | Status | Vectors |",
              "|---|---|---|---|---|---|---|---|---|---|---|"]
    lines += rows
    lines.append("")
    text = "\n".join(lines)

    if problems:
        print("\n".join(problems), file=sys.stderr)
        return 1
    if check:
        # Compare the rows' ids only, so that a change that merely moves a source line does not
        # fail CI; a new or removed candidate does.
        ids = lambda t: re.findall(r"^\| ([^ |]+) \| ", t.split("## Items", 1)[-1], re.M)
        if not OUT.exists() or ids(OUT.read_text()) != ids(text):
            print(f"{OUT.relative_to(ROOT)} is out of date: run scripts/gen_readings_inventory.py",
                  file=sys.stderr)
            return 1
        print(f"readings inventory up to date ({total} rows)")
        return 0
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(text)
    print(f"wrote {OUT.relative_to(ROOT)} ({total} rows)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
