#!/usr/bin/env python3
"""Make the signed readings seeds (chunk 2 of the readings backlog: STF vectors for readings that
differ only in which rejection fires first, `blk: order` in docs/vectors/readings-classification.json).

Each case starts from a davxy tiny STF vector (v0.8.0 tag, stf/reports from master; fetched by
scripts/fetch-jam-vectors.sh into vendor/jam-test-vectors), replaces every Ed25519 signature with the
placeholder "sign", and applies a mutation. `readingsgen` (Tests/ReadingsGen.lean) later fills each
placeholder with a real signature by a JIP-5 development key (Tests/ReadingsSign.lean) and takes the
expected error from the model with v0.8.1 crypto. A pair case makes two conditions fail at once;
its seed decides which of them a reading checks first.

    scripts/make_signed_readings_seeds.py           # write Tests/readings-seeds/<fmt>/<id>.json and
                                                    # vectors/readings/<fmt>/<id>.md
    scripts/make_signed_readings_seeds.py --verify  # run readingsgen: each base with fresh
        # signatures must be accepted, each seed must give its predicted error, and each pair's two
        # one-condition variants must each give their own error (so each condition fails alone)

The seeds are committed, so CI needs neither this script nor vendor/.
"""
import copy, json, os, subprocess, sys, tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
STF = os.path.join(ROOT, "vendor", "jam-test-vectors", "stf")
GEN = os.path.join(ROOT, ".lake", "build", "bin", "readingsgen")

BASES = {
    "disputes": "disputes/tiny/progress_with_verdicts-4.json",
    "assurances": "assurances/tiny/some_assurances-1.json",
    "reports": "reports/tiny/multiple_reports-1.json",
}
ENGAGED = "reports/tiny/core_engaged-1.json"


def load(rel):
    with open(os.path.join(STF, rel)) as f:
        return json.load(f)


def h(byte):
    return "0x" + format(byte, "02x") * 32


def resign(x):
    """Every "signature" field replaced by the placeholder "sign"."""
    if isinstance(x, dict):
        return {k: ("sign" if k == "signature" else resign(v)) for k, v in x.items()}
    if isinstance(x, list):
        return [resign(v) for v in x]
    return x


def base(fmt):
    d = load(BASES[fmt])
    seed = {"input": resign(d["input"]), "pre_state": d["pre_state"]}
    if fmt == "reports":
        # one guarantee (core 0) unless a case adds the second back
        seed["second"] = seed["input"]["guarantees"][1]
        seed["input"]["guarantees"] = seed["input"]["guarantees"][:1]
    return seed


# ---------------------------------------------------------------- disputes
# Base: davxy progress_with_verdicts-4 (tau 0, psi empty). V1 = good verdict on T1 (5 votes ⊤,
# judges 0-4), V2 = bad verdict on T2 (5 votes ⊥); culprits C1 (key ad93…), C2 (key cab2…) on T2;
# fault F1 on T1 (vote ⊥, key 4418…). k has 6 keys, so 5 judgments are needed (eq. 10.3).

def D(s):
    return s["input"]["disputes"]


def T1(s):
    return D(s)["verdicts"][0]["target"]


def verdict(s, t):
    return next(v for v in D(s)["verdicts"] if v["target"] == t)


def d_many_verdicts(s):
    D(s)["verdicts"] = [copy.deepcopy(D(s)["verdicts"][0]) for _ in range(17)]


def d_many_culprits(s):
    D(s)["culprits"] = [copy.deepcopy(D(s)["culprits"][0]) for _ in range(17)]


def d_many_faults(s):
    D(s)["faults"] = [copy.deepcopy(D(s)["faults"][0]) for _ in range(17)]


def d_swap_verdicts(s):
    D(s)["verdicts"].reverse()


def d_age(t1):
    def f(s):
        verdict(s, t1)["age"] = 2
    return f


def d_swap_votes(t1):
    def f(s):
        v = verdict(s, t1)["votes"]
        v[0], v[1] = v[1], v[0]
    return f


def d_drop_vote3(t1):
    def f(s):
        v = verdict(s, t1)
        v["votes"] = [j for j in v["votes"] if j["index"] != 3]
    return f


def d_vote4_index6(t1):
    def f(s):
        for j in verdict(s, t1)["votes"]:
            if j["index"] == 4:
                j["index"] = 6
    return f


def d_vote0_bad(t1):
    def f(s):
        verdict(s, t1)["votes"][0]["signature"] = "sign:bad"
    return f


def d_judged(t1):
    def f(s):
        s["pre_state"]["psi"]["good"] = [t1]
    return f


def d_split(t1):
    def f(s):
        for j in verdict(s, t1)["votes"]:
            if j["index"] >= 3:
                j["vote"] = False
    return f


def d_swap_culprits(s):
    D(s)["culprits"].reverse()


def culprit(s, key_prefix):
    return next(c for c in D(s)["culprits"] if c["key"].startswith(key_prefix))


def d_c1_target_t1(t1):
    def f(s):
        culprit(s, "0xad93")["target"] = t1
    return f


def d_c1_unknown(s):
    culprit(s, "0xad93")["key"] = h(0x01)


def d_c2_bad(s):
    culprit(s, "0xcab2")["signature"] = "sign:bad"


def d_c1_bad(s):
    culprit(s, "0xad93")["signature"] = "sign:bad"


def d_dup_fault(s):
    D(s)["faults"] = [D(s)["faults"][0], copy.deepcopy(D(s)["faults"][0])]


def d_fault_true(s):
    for f in D(s)["faults"]:
        f["vote"] = True


def d_f1_unknown(s):
    D(s)["faults"][0]["key"] = h(0x01)


def d_f2_bad(s):
    f2 = copy.deepcopy(D(s)["faults"][0])
    f2["key"] = s["pre_state"]["kappa"][4]["ed25519"]  # 8b8c…, after 4418… and 0x0101…
    f2["signature"] = "sign:bad"
    D(s)["faults"].append(f2)


def d_f1_bad(s):
    D(s)["faults"][0]["signature"] = "sign:bad"


def d_t3(s):
    v3 = copy.deepcopy(D(s)["verdicts"][0])
    v3["target"] = h(0xEE)
    D(s)["verdicts"].append(v3)


def d_c1_offender(s):
    s["pre_state"]["psi"]["offenders"] = [culprit(s, "0xad93")["key"]]


# ---------------------------------------------------------------- assurances
# Base: davxy some_assurances-1 (slot 12, both cores engaged, assurers 0-5, bitfields
# 02 01 03 03 03 01).

def A(s):
    return s["input"]["assurances"]


def a_a0_index7(s):
    A(s)[0]["validator_index"] = 7


def a_swap34(s):
    A(s)[3], A(s)[4] = A(s)[4], A(s)[3]


def a_a1_index0(s):
    A(s)[1]["validator_index"] = 0


def a_a1_bad(s):
    A(s)[1]["signature"] = "sign:bad"


def a_a0_bad(s):
    A(s)[0]["signature"] = "sign:bad"


def a_core1_empty(s):
    # ρ[1] emptied; a0 keeps its bit for core 1 (bitfield 02), the others assure core 0 only
    s["pre_state"]["avail_assignments"][1] = None
    for a in A(s)[1:]:
        a["bitfield"] = "0x01"


# ---------------------------------------------------------------- reports
# Base: davxy multiple_reports-1 with only its first guarantee G0 (core 0, slot 14 = rotation 3,
# signers 1, 4, 5, service 42 with min_item_gas 10, anchor = recent block at slot 12). Its second
# guarantee G1 (core 1, signers 0, 2) is added back where a case needs two.

def G(s, i=0):
    return s["input"]["guarantees"][i]


def R(s, i=0):
    return G(s, i)["report"]


def r_add_g1(s):
    s["input"]["guarantees"].append(copy.deepcopy(s["second"]))


def r_g1_first(s):
    s["input"]["guarantees"].reverse()


def r_g1_core2(s):
    next(g for g in s["input"]["guarantees"] if g["report"]["package_spec"]["hash"].startswith("0xc7e6"))["report"]["core_index"] = 2


def r_core2(s):
    R(s)["core_index"] = 2


def r_signers(*vs):
    def f(s):
        G(s)["signatures"] = [{"validator_index": v, "signature": "sign"} for v in vs]
    return f


def r_slot(t):
    def f(s):
        G(s)["slot"] = t
    return f


def r_offender(v):
    def f(s):
        s["pre_state"]["offenders"] = [s["pre_state"]["curr_validators"][v]["ed25519"]]
    return f


def r_bad_sig_of(v):
    def f(s):
        for c in G(s)["signatures"]:
            if c["validator_index"] == v:
                c["signature"] = "sign:bad"
    return f


def r_no_results(s):
    R(s)["results"] = []


def r_prereqs9(s):
    R(s)["context"]["prerequisites"] = [h(i) for i in range(0x10, 0x19)]


def r_big_output(s):
    R(s)["auth_output"] = "0x" + "00" * 49152


def r_shards5(s):
    R(s)["package_spec"]["erasure_shards"] = 5


def r_engaged(s):
    s["pre_state"]["avail_assignments"][0] = load(ENGAGED)["pre_state"]["avail_assignments"][0]


def r_unauthorized(s):
    R(s)["authorizer_hash"] = h(0xEE)


def r_service99(s):
    R(s)["results"][0]["service_id"] = 99


def r_gas5(s):
    R(s)["results"][0]["accumulate_gas"] = 5


def r_digest_gas_1e7(s):
    d = copy.deepcopy(R(s)["results"][0])
    d["accumulate_gas"] = 10_000_000
    d["refine_load"] = {k: 0 for k in d["refine_load"]}
    R(s)["results"].append(d)


def r_load(field, n):
    def f(s):
        R(s)["results"][0]["refine_load"][field] = n
    return f


def r_exports_count(n):
    def f(s):
        R(s)["package_spec"]["exports_count"] = n
    return f


def r_exports_both(n):
    def f(s):
        R(s)["results"][0]["refine_load"]["exports"] = n
        R(s)["package_spec"]["exports_count"] = n
    return f


def r_length(n):
    def f(s):
        R(s)["package_spec"]["length"] = n
    return f


def r_auth_gas(n):
    def f(s):
        R(s)["auth_gas_used"] = n
    return f


def r_g1_same_package(s):
    R(s, 1)["package_spec"]["hash"] = R(s, 0)["package_spec"]["hash"]


def r_ctx(field, val):
    def f(s):
        R(s)["context"][field] = val
    return f


def r_known(s):
    s["input"]["known_packages"] = sorted(s["input"]["known_packages"] + [R(s)["package_spec"]["hash"]])


def r_lookup_bogus(s):
    R(s)["segment_root_lookup"] = [{"work_package_hash": h(0xDD), "segment_tree_root": h(0xDC)}]


def r_prereq_bogus(s):
    R(s)["context"]["prerequisites"] = [h(0xCC)]


def r_code_hash(s):
    R(s)["results"][0]["code_hash"] = h(0xBB)


def r_g1_unauthorized(s):
    R(s, 1)["authorizer_hash"] = h(0xEE)


def seq(*fs):
    def f(s):
        for g in fs:
            g(s)
    return f


# ---------------------------------------------------------------- cases
# (id, fmt, title, [mutations of the seed], expected error,
#  [(mutations, error) for each condition alone] or None, input text, other reading)

DISP = "GP v0.8.1 §10.2 (`judgments.tex`:25–117): the bounds of eq. `disputesextrinsics` (:28–43), the age and judgment conditions (:45–60), culprits and faults (:62–75), orders and novelty (:77–88), V and the faults that good verdicts need (:94–117). The paper names no errors and orders none of these conditions; jam-lean checks them in the order of README note 29 (`JAM.disputesTransition`)."
ASSU = "GP v0.8.1 §11.2.1 (`reporting_assurance.tex`:148–175): a_v ∈ ℕ_{|κ|} (eq. `xtassurances`, :151–157), order and uniqueness (:159–162), the signature (eq. `assurancesig`, :164–169), a set bit needs an engaged core (:171–175). The paper names no errors and orders none of these conditions; jam-lean checks each assurance in turn, in that order (README note 30, `JAM.checkAssurance`)."
REP = "GP v0.8.1 §11.4 (`reporting_assurance.tex`:262–443): the credential (eq. `guarantee`, :265–272), the core order (:274–278), credential order (:280–283), signers, assignment and slot (eq. `guarantorsig`, :285–304), shards (:316–319), free core and authorizer (eq. `reportcoresareunused`, :321–325), gas (:327–332), the work-package limits (eq. `reportrefineload`, :334–346), novelty within the extrinsic (:367–370), anchor (:372–375), known packages (:393–411), prerequisites and segment-root lookups (:413–436), code hashes (eq. `reportcodesarecorrect`, :440–443); the report's shape is §11.1 (|r_d| in eq. `workreport`, :34; eq. `limitreportdeps`, :51; eq. `limitworkreportsize`, :126). The paper names no errors and orders none of these conditions; jam-lean checks them in the order of README note 32 (`JAM.guarantees`)."



def cases():
    t1 = base("disputes")["input"]["disputes"]["verdicts"][0]["target"]
    N29 = "N29 part a (README note 29)"
    out = []

    def dpair(n, title, ma, ea, mb, eb, inp):
        out.append((f"N29a-{n}", "disputes", title, [ma, mb], ea, [([ma], ea), ([mb], eb)], inp,
                    f"checking the second condition first gives `{eb}`", DISP, N29))

    dpair(1, "17 verdicts and 17 culprits", d_many_verdicts, "too_many_verdicts", d_many_culprits, "too_many_culprits",
          "𝔼_V is 17 copies of V1 and 𝔼_C 17 copies of C1")
    dpair(2, "17 culprits and 17 faults", d_many_culprits, "too_many_culprits", d_many_faults, "too_many_faults",
          "𝔼_C is 17 copies of C1 and 𝔼_F 17 copies of F1")
    dpair(3, "17 faults and verdicts out of order", d_many_faults, "too_many_faults", d_swap_verdicts, "verdicts_not_sorted_unique",
          "𝔼_F is 17 copies of F1 and the two verdicts are swapped")
    dpair(4, "verdicts out of order and a verdict too old", d_swap_verdicts, "verdicts_not_sorted_unique", d_age(t1), "bad_judgement_age",
          "the two verdicts are swapped and V1's epoch index is 2 (τ = 0, so only 0 is allowed)")
    dpair(5, "a verdict too old with its judgments out of order", d_age(t1), "bad_judgement_age", d_swap_votes(t1), "judgements_not_sorted_unique",
          "V1's epoch index is 2 and its first two judgments are swapped")
    dpair(6, "judgments out of order and too few", d_swap_votes(t1), "judgements_not_sorted_unique", d_drop_vote3(t1), "bad_votes_count",
          "V1's first two judgments are swapped and its judgment by validator 3 is removed (4 judgments, 5 needed)")
    dpair(7, "too few judgments, one by an index out of range", d_drop_vote3(t1), "bad_votes_count", d_vote4_index6(t1), "bad_validator_index",
          "V1 has 4 judgments, the last by judge index 6 (|k| = 6)")
    dpair(8, "a bad signature on the first judgment, an index out of range on the last", d_vote0_bad(t1), "bad_signature", d_vote4_index6(t1), "bad_validator_index",
          "V1's first judgment is signed by another key and its last has judge index 6; jam-lean checks each judgment's index and signature before the next judgment's")
    dpair(9, "a bad judgment signature on a verdict already judged", d_vote0_bad(t1), "bad_signature", d_judged(t1), "already_judged",
          "V1's first judgment is signed by another key and T1 is already in ψ_G")
    dpair(10, "a verdict already judged with an invalid split", d_judged(t1), "already_judged", d_split(t1), "bad_vote_split",
          "T1 is in ψ_G and V1's judgments by validators 3 and 4 are ⊥ (3 of 5 ⊤: V undefined)")
    dpair(11, "an invalid split and culprits out of order", d_split(t1), "bad_vote_split", d_swap_culprits, "culprits_not_sorted_unique",
          "V1 has 3 of 5 ⊤ judgments and the two culprits are swapped")
    dpair(12, "culprits out of order, one on a good report", d_swap_culprits, "culprits_not_sorted_unique", d_c1_target_t1(t1), "culprits_verdict_not_bad",
          "the two culprits are swapped and C1 names T1, which V1 makes good")
    dpair(13, "a culprit on a good report with an unknown key", d_c1_target_t1(t1), "culprits_verdict_not_bad", d_c1_unknown, "bad_guarantor_key",
          "C1 names T1 and its key is 0x0101…01, in no validator set")
    dpair(14, "an unknown culprit key, then a bad culprit signature", d_c1_unknown, "bad_guarantor_key", d_c2_bad, "bad_signature",
          "C1's key is 0x0101…01 and C2 is signed by another key")
    dpair(15, "a bad culprit signature and duplicate faults", d_c1_bad, "bad_signature", d_dup_fault, "faults_not_sorted_unique",
          "C1 is signed by another key and 𝔼_F is [F1, F1]")
    dpair(16, "duplicate faults with the wrong vote", d_dup_fault, "faults_not_sorted_unique", d_fault_true, "fault_verdict_wrong",
          "𝔼_F is [F1, F1] and F1's vote is ⊤ (T1 is good)")
    dpair(17, "a fault with the wrong vote and an unknown key", d_fault_true, "fault_verdict_wrong", d_f1_unknown, "bad_auditor_key",
          "F1's vote is ⊤ and its key is 0x0101…01")
    dpair(18, "an unknown fault key, then a bad fault signature", d_f1_unknown, "bad_auditor_key", d_f2_bad, "bad_signature",
          "F1's key is 0x0101…01 and a second fault F2 on T1 (vote ⊥, key κ[4] = 8b8c…) is signed by another key")
    dpair(19, "a bad fault signature and a good verdict without a fault", d_f1_bad, "bad_signature", d_t3, "not_enough_faults",
          "F1 is signed by another key and a third verdict, a copy of V1 on 0xeeee…ee, has no fault")

    N29c = "N29 part c (README note 29, 'Offender keys')"
    out.append(("N29c-1", "disputes", "a culprit key already in ψ_O", [d_c1_offender], "offender_already_reported", None,
                "C1's key (κ[1] = ad93…) is in ψ_O",
                "one error for every key outside k gives `bad_guarantor_key`, the error of N29c-2", DISP, N29c))
    out.append(("N29c-2", "disputes", "a culprit key in no validator set", [d_c1_unknown], "bad_guarantor_key", None,
                "C1's key is 0x0101…01, in neither κ, λ nor ψ_O",
                "one error for every key outside k gives `offender_already_reported`, the error of N29c-1", DISP, N29c))

    N30 = "N30 (README note 30)"

    def apair(n, title, ma, ea, mb, eb, inp, alt):
        out.append((f"N30-{n}", "assurances", title, [ma, mb], ea, [([ma], ea), ([mb], eb)], inp, alt, ASSU, N30))

    apair(1, "an assurer index out of range, then assurers out of order", a_a0_index7, "bad_validator_index", a_swap34, "not_sorted_or_unique_assurers",
          "the first assurance's validator index is 7 (|κ| = 6) and the assurances of validators 3 and 4 are swapped",
          "checking the order of the whole extrinsic before each index gives `not_sorted_or_unique_assurers`")
    apair(2, "a duplicate assurer with a bad signature", a_a1_index0, "not_sorted_or_unique_assurers", a_a1_bad, "bad_signature",
          "the second assurance's validator index is 0, like the first, and it is signed by a key other than κ[0]'s",
          "checking signatures before the order gives `bad_signature`")
    apair(3, "a bad signature on an assurance with a bit on an empty core", a_a0_bad, "bad_signature", a_core1_empty, "core_not_engaged",
          "ρ[1] is empty; the first assurance (bitfield 02, core 1) is signed by another key, the others assure core 0 only (bitfield 01)",
          "checking the bits before the signature gives `core_not_engaged`")

    N32a = "N32 part a (README note 32)"

    def rpair(n, title, ma, ea, mb, eb, inp, pre=None, combo=None):
        pre = [pre] if pre else []
        out.append((f"N32a-{n}", "reports", title, pre + (combo or [ma, mb]), ea, [(pre + [ma], ea), (pre + [mb], eb)], inp,
                    f"checking the second condition first gives `{eb}`", REP, N32a))

    rpair(1, "guarantees out of core order, one on a core out of range", r_g1_first, "out_of_order_guarantee", r_g1_core2, "bad_core_index",
          "both guarantees, the second (G1) placed first and its core index 2 (C = 2)", pre=r_add_g1)
    rpair(2, "a core out of range with one signature", r_core2, "bad_core_index", r_signers(1), "insufficient_guarantees",
          "G0's core index is 2 and its credential has only validator 1's signature")
    rpair(3, "four signatures with a duplicate", r_signers(1, 3, 4, 5), "insufficient_guarantees", r_signers(4, 1, 5), "not_sorted_or_unique_guarantors",
          "G0's credential is validators 1, 4, 5, 4 (four signatures, not sorted and unique); alone: 1, 3, 4, 5 and 4, 1, 5",
          combo=[r_signers(1, 4, 5, 4)])
    rpair(4, "signers out of order on a report from the future", r_signers(4, 1, 5), "not_sorted_or_unique_guarantors", r_slot(15), "future_report_slot",
          "G0's credential is validators 4, 1, 5 and its timeslot is 15 (τ' = 14)")
    rpair(5, "a report from the future with a signer out of range", r_slot(15), "future_report_slot", r_signers(1, 4, 6), "bad_validator_index",
          "G0's timeslot is 15 and its credential is validators 1, 4, 6 (|κ| = 6)")
    rpair(6, "a report from before the last rotation with a signer out of range", r_slot(7), "report_epoch_before_last", r_signers(1, 4, 6), "bad_validator_index",
          "G0's timeslot is 7 (rotation 1; τ' = 14 is rotation 3) and its credential is validators 1, 4, 6")
    rpair(7, "a signer not assigned to the core, then a signer out of range", r_signers(0, 4, 5), "wrong_assignment", r_signers(1, 4, 6), "bad_validator_index",
          "G0's credential is validators 0, 4, 6: validator 0 is assigned to core 1, and index 6 is out of range; jam-lean checks each credential's index, assignment, key and signature before the next credential's; alone: 0, 4, 5 and 1, 4, 6",
          combo=[r_signers(0, 4, 6)])
    rpair(8, "a signer not assigned to the core who is an offender", r_signers(0, 4, 5), "wrong_assignment", r_offender(1), "banned_validator",
          "G0's credential is validators 0, 4, 5 and κ[0]'s key is in ψ_O; alone: validators 0, 4, 5 with ψ_O empty, and validators 1, 4, 5 with κ[1]'s key in ψ_O",
          combo=[r_signers(0, 4, 5), r_offender(0)])
    rpair(9, "a banned signer, then a bad signature", r_offender(1), "banned_validator", r_bad_sig_of(4), "bad_signature",
          "κ[1]'s key is in ψ_O (validator 1 signs with its own key) and validator 4's signature is by another key")
    rpair(10, "a bad signature on a report with no digests", r_bad_sig_of(4), "bad_signature", r_no_results, "missing_work_results",
          "validator 4's signature is by another key and the report has no work digests")
    rpair(11, "no digests and too many dependencies", r_no_results, "missing_work_results", r_prereqs9, "too_many_dependencies",
          "the report has no work digests and 9 prerequisites (𝖩 = 8)")
    rpair(12, "too many dependencies and a report too big", r_prereqs9, "too_many_dependencies", r_big_output, "work_report_too_big",
          "the report has 9 prerequisites and an authorizer trace of 49152 octets (with the digest's output, over 𝖶_R = 49152)")
    rpair(13, "a report too big with the wrong shard count", r_big_output, "work_report_too_big", r_shards5, "bad_erasure_shards",
          "the authorizer trace is 49152 octets and the shard count is 5 (|κ'| = 6)")
    rpair(14, "the wrong shard count on an engaged core", r_shards5, "bad_erasure_shards", r_engaged, "core_engaged",
          "the shard count is 5 and ρ[0] holds the report of davxy core_engaged-1 (registered at 13)")
    rpair(15, "an engaged core with an unknown authorizer", r_engaged, "core_engaged", r_unauthorized, "core_unauthorized",
          "ρ[0] is engaged and the authorizer hash 0xeeee…ee is not in α[0]")
    rpair(16, "an unknown authorizer and a digest for no service", r_unauthorized, "core_unauthorized", r_service99, "bad_service_id",
          "the authorizer hash is not in α[0] and the digest names service 99, which has no account")
    rpair(17, "a digest below its service's minimum gas, then too much gas in total", r_gas5, "service_item_gas_too_low", r_digest_gas_1e7, "work_report_gas_too_high",
          "the digest's gas limit is 5 (minimum 10) and a second digest for service 42 with gas limit 10⁷ (no refine load) takes the sum over 𝖦_A = 10⁷")
    rpair(18, "too much gas in total with refine gas over its limit", r_digest_gas_1e7, "work_report_gas_too_high", r_load("gas_used", 1_000_000_001), "refine_load_too_high",
          "a second digest takes the gas sum over 𝖦_A, and the first used 10⁹ + 1 refine gas (𝖦_R = 10⁹)")
    rpair(19, "auth gas over its limit and a package twice in the extrinsic", r_auth_gas(50_000_001), "auth_gas_too_high", r_g1_same_package, "duplicate_package",
          "both guarantees; G0's authorizer used 5·10⁷ + 1 gas (𝖦_I = 5·10⁷) and G1 has G0's package hash", pre=r_add_g1)
    rpair(20, "a package twice in the extrinsic with an unknown anchor", r_g1_same_package, "duplicate_package", r_ctx("anchor", h(0xEE)), "anchor_not_recent",
          "both guarantees; G1 has G0's package hash and G0's anchor is 0xeeee…ee, in no recent block; jam-lean checks duplicates in the extrinsic before any report's context", pre=r_add_g1)
    rpair(21, "an anchor with the wrong state root and beefy root", r_ctx("state_root", h(0xEE)), "bad_state_root", r_ctx("beefy_root", h(0xEE)), "bad_beefy_mmr_root",
          "G0's anchor hash is a recent block's, but its state root and beefy root are 0xeeee…ee")
    rpair(22, "an anchor with the wrong beefy root and slot", r_ctx("beefy_root", h(0xEE)), "bad_beefy_mmr_root", r_ctx("anchor_slot", 11), "bad_anchor_slot",
          "G0's anchor hash is a recent block's, but its beefy root is 0xeeee…ee and its slot 11 (the block's is 12)")
    rpair(23, "an anchor with the wrong slot on a known package", r_ctx("anchor_slot", 11), "bad_anchor_slot", r_known, "duplicate_package",
          "G0's anchor slot is 11 and its package hash is in the known packages")
    rpair(24, "a known package with an unknown segment-root lookup", r_known, "duplicate_package", r_lookup_bogus, "segment_root_lookup_invalid",
          "G0's package hash is known and its segment-root lookup names package 0xdddd…dd, reported nowhere")
    rpair(25, "an unknown segment-root lookup and an unknown prerequisite", r_lookup_bogus, "segment_root_lookup_invalid", r_prereq_bogus, "dependency_missing",
          "G0's segment-root lookup names package 0xdddd…dd and its prerequisite is 0xcccc…cc, both reported nowhere")
    rpair(26, "an unknown prerequisite and the wrong code hash", r_prereq_bogus, "dependency_missing", r_code_hash, "bad_code_hash",
          "G0's prerequisite is 0xcccc…cc and its digest's code hash is 0xbbbb…bb (service 42's is 0x6470…)")
    rpair(27, "a bad anchor on the first guarantee, an unknown authorizer on the second", r_ctx("anchor", h(0xEE)), "anchor_not_recent", r_g1_unauthorized, "core_unauthorized",
          "both guarantees; G0's anchor is in no recent block and G1's authorizer is not in α[1]. jam-lean checks every guarantee's own conditions before any report's context, so the later guarantee's error wins", pre=r_add_g1)
    # in N32a-27 the model's error is the second one: fix the expectation and the other reading
    last = out[-1]
    out[-1] = (last[0], last[1], last[2], last[3], "core_unauthorized", last[5], last[6],
               "checking each guarantee completely, in order, gives `anchor_not_recent`", last[8], last[9])

    A2 = "v0.8.1-A2 (`docs/upstream-candidates.md`; README note 32, 'Work-package limits')"
    LOAD = REP.replace("README note 32 (`JAM.guarantees`)", "README note 32: the rows of eq. `reportrefineload` in the paper's order (`JAM.checkReportLoad`)")

    def lpair(n, title, ma, ea, mb, eb, inp, combo=None):
        out.append((f"A2-{n}", "reports", title, combo or [ma, mb], ea, [([ma], ea), ([mb], eb)], inp,
                    f"checking the second row first gives `{eb}`", LOAD, A2))

    lpair(1, "too many imports and the wrong export count", r_load("imports", 3073), "refine_load_too_high", r_exports_count(16), "bad_exports_count",
          "the digest imports 3073 segments (𝖶_M = 3072) and the package's export count is 16 (the digest exports 17)")
    lpair(2, "the wrong export count with exports over their limit", r_exports_count(16), "bad_exports_count", r_exports_both(3073), "refine_load_too_high",
          "the digest exports 3073 segments and the package's export count is 17 (𝖶_X = 3072); alone: the count 16 with 17 exports, and both 3073",
          combo=[r_load("exports", 3073)])
    lpair(3, "input over its limit and a bundle too big", r_load("extrinsic_size", 13_791_361), "refine_load_too_high", r_length(13_904_951), "bundle_too_big",
          "the digest's extrinsic size is 13791361 (with its imports, over 𝖶_I = 13791360) and the bundle length 13904951 (𝖶_B = 13904950)")
    lpair(4, "a bundle too big and auth gas over its limit", r_length(13_904_951), "bundle_too_big", r_auth_gas(50_000_001), "auth_gas_too_high",
          "the bundle length is 13904951 and the authorizer used 5·10⁷ + 1 gas (𝖦_I = 5·10⁷)")

    A53 = "v0.8.1-A53 (`docs/upstream-candidates.md`)"
    out.append(("A53", "reports", "a digest for no service, below any minimum gas", [r_service99, r_gas5], "bad_service_id",
                [([r_service99], "bad_service_id"), ([r_gas5], "service_item_gas_too_low")],
                "the digest names service 99, which has no account, with gas limit 5 (service 42's minimum is 10)",
                "reading δ[99] as an account with some minimum, or checking the minimum first, gives `service_item_gas_too_low`",
                REP + " δ[d_s] is undefined for d_s ∉ 𝒦(δ) (eq. `reportcodesarecorrect` and the gas condition at :331).", A53))

    out.append(("N32b", "reports", "a guarantee signed by an offender", [r_offender(1)], "banned_validator", None,
                "κ[1]'s key is in ψ_O; validator 1 signs G0 with its own key, which Φ (eq. `blacklistfilter`) replaces with the null key in 𝐤",
                "checking the signature against the null key, as the paper writes it, gives `bad_signature`",
                REP, "N32 part b (README note 32, 'Banned keys')"))
    out.append(("N32c", "reports", "an anchor found by hash with the wrong state root and slot", [r_ctx("state_root", h(0xEE)), r_ctx("anchor_slot", 11)], "bad_state_root", None,
                "G0's anchor hash is a recent block's, but its state root is 0xeeee…ee and its slot 11 (the block's is 12)",
                "one error for any anchor with no matching recent block gives `anchor_not_recent`; naming fields in another order gives `bad_anchor_slot`",
                REP, "N32 part c (README note 32, 'Split conditions')"))
    return out


def build(fmt, muts):
    s = base(fmt)
    for m in muts:
        m(s)
    s.pop("second", None)
    return s


def md(c):
    cid, fmt, title, muts, err, singles, inp, alt, paper, ref = c
    base_name = os.path.basename(BASES[fmt])[:-5]
    lines = [f"# {cid}: {title}", "",
             f"- **Id:** {ref}.",
             f"- **Paper:** {paper}",
             f"- **Input:** davxy `{base_name}` (tiny, v0.8.0)" + (" with its first guarantee only" if fmt == "reports" else "")
             + f", every signature re-made by a JIP-5 development key (`Tests/ReadingsSign.lean`); {inp}.",
             f"- **jam-lean (this vector's expected output):** `err {err}`, state unchanged."]
    if singles:
        lines.append("- **Each condition alone:** " + "; ".join(f"`{e}`" for _, e in singles)
                     + " (checked by `scripts/make_signed_readings_seeds.py --verify`).")
    lines += [f"- **Other reading:** {alt}.",
              f"- Generated by `scripts/gen-readings-vectors.sh` from `Tests/readings-seeds/{fmt}/{cid}.json`"
              f" (made by `scripts/make_signed_readings_seeds.py`); run by `lake build {fmt}test`.", ""]
    return "\n".join(lines)


def run(fmt, seed):
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump(seed, f)
    try:
        p = subprocess.run([GEN, fmt, f.name], capture_output=True, text=True)
    finally:
        os.unlink(f.name)
    if p.returncode != 0:
        return "accepted" if "accepts" in p.stderr else "error: " + p.stderr.strip()
    return json.loads(p.stdout)["output"]["err"]


def main():
    cs = cases()
    if "--verify" in sys.argv:
        bad = 0
        for fmt in BASES:
            r = run(fmt, build(fmt, []))
            print(f"base {fmt}: {r}")
            bad += r != "accepted"
        for c in cs:
            cid, fmt, _, muts, err, singles, *_ = c
            r = run(fmt, build(fmt, muts))
            ok = r == err
            msg = f"{cid}: {r}" + ("" if ok else f" (expected {err})")
            for ms, e in singles or []:
                rs = run(fmt, build(fmt, ms))
                if rs != e:
                    ok = False
                    msg += f"; alone {rs} (expected {e})"
            print(("ok   " if ok else "FAIL ") + msg)
            bad += not ok
        sys.exit(1 if bad else 0)
    for c in cs:
        cid, fmt = c[0], c[1]
        os.makedirs(os.path.join(ROOT, "Tests", "readings-seeds", fmt), exist_ok=True)
        os.makedirs(os.path.join(ROOT, "vectors", "readings", fmt), exist_ok=True)
        with open(os.path.join(ROOT, "Tests", "readings-seeds", fmt, cid + ".json"), "w") as f:
            json.dump(build(fmt, c[3]), f, indent=2)
            f.write("\n")
        with open(os.path.join(ROOT, "vectors", "readings", fmt, cid + ".md"), "w") as f:
            f.write(md(c))
        print("wrote", fmt, cid)


if __name__ == "__main__":
    main()
