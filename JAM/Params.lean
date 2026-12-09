import JAM.Constants
import JAM.Codec

/-!
# Chain parameters

The protocol constants that the `fetch` host call reports (case 0, GP v0.8.1 Appendix B), in its
order. `full` is the Gray Paper's chain (`JAM.Constants`, generated from `definitions.tex`). `tiny`
is the test-vector chain of davxy/jam-test-vectors (README "Chainspec Parameters"), which differs
from `full` only in the values listed there. The v0.8.0 vectors were made with v0.8.0's values of
the constants v0.8.1 changed; the test harnesses use those (`Tests.V080`). `fuzz` is the conformance
fuzzer's chain (jam-conformance/jam-fuzzing PR 237, commit `1b85472`), also test configuration.
-/

namespace JAM

open Constants

/-- The parameters `fetch` case 0 encodes, in its order (GP Appendix B, $\Omega_Y$). -/
structure Params where
  itemDeposit : Nat        -- 𝖡_I
  byteDeposit : Nat        -- 𝖡_L
  baseDeposit : Nat        -- 𝖡_S
  coreCount : Nat          -- 𝖢
  expungePeriod : Nat      -- 𝖣
  epochLen : Nat           -- 𝖤
  reportAccGas : Nat       -- 𝖦_A
  packageAuthGas : Nat     -- 𝖦_I
  packageRefGas : Nat      -- 𝖦_R
  blockAccGas : Nat        -- 𝖦_T
  recentHistoryLen : Nat   -- 𝖧
  maxPackageItems : Nat    -- 𝖨
  maxReportDeps : Nat      -- 𝖩
  maxBlockTickets : Nat    -- 𝖪
  maxLookupAnchorAge : Nat -- 𝖫
  authPoolSize : Nat       -- 𝖮
  slotSeconds : Nat        -- 𝖯
  authQueueSize : Nat      -- 𝖰
  rotationPeriod : Nat     -- 𝖱
  maxPackageXts : Nat      -- 𝖳
  assuranceTimeout : Nat   -- 𝖴
  maxAuthCodeSize : Nat    -- 𝖶_A
  maxInputSize : Nat       -- 𝖶_I (v0.8.1 #563: this slot held 𝖶_B in v0.8.0)
  maxServiceCodeSize : Nat -- 𝖶_C
  maxPackageImports : Nat  -- 𝖶_M
  maxReportVarSize : Nat   -- 𝖶_R
  memoSize : Nat           -- 𝖶_T
  maxPackageExports : Nat  -- 𝖶_X
  epochTailStart : Nat     -- 𝖸

/-- The Gray Paper's full chain. -/
def Params.full : Params :=
  { itemDeposit := Citemdeposit, byteDeposit := Cbytedeposit, baseDeposit := Cbasedeposit,
    coreCount := Ccorecount, expungePeriod := Cexpungeperiod, epochLen := Cepochlen,
    reportAccGas := Creportaccgas, packageAuthGas := Cpackageauthgas,
    packageRefGas := Cpackagerefgas, blockAccGas := Cblockaccgas,
    recentHistoryLen := Crecenthistorylen, maxPackageItems := Cmaxpackageitems,
    maxReportDeps := Cmaxreportdeps, maxBlockTickets := Cmaxblocktickets,
    maxLookupAnchorAge := Cmaxlookupanchorage, authPoolSize := Cauthpoolsize,
    slotSeconds := Cslotseconds, authQueueSize := Cauthqueuesize,
    rotationPeriod := Crotationperiod, maxPackageXts := Cmaxpackagexts,
    assuranceTimeout := Cassurancetimeoutperiod, maxAuthCodeSize := Cmaxauthcodesize,
    maxInputSize := Cmaxinputsize, maxServiceCodeSize := Cmaxservicecodesize,
    maxPackageImports := Cmaxpackageimports, maxReportVarSize := Cmaxreportvarsize,
    memoSize := Cmemosize, maxPackageExports := Cmaxpackageexports,
    epochTailStart := Cepochtailstart }

/-- The test vectors' tiny chain: 2 cores, an expunge period of 32 and epochs of 12 slots, tail
    start 10, 3 tickets per extrinsic, rotation period 4, $\mathsf{G}_T = 20{,}000{,}000$ and
    $\mathsf{G}_R = 1{,}000{,}000{,}000$ (the vectors' README), a lookup-anchor age
    $\mathsf{L} = 24$, $\mathsf{G}_A = 10{,}000{,}000$ and $\mathsf{G}_I = 50{,}000{,}000$. The paper
    defines only the full chain, so these are test configuration. The README does not list
    $\mathsf{L}$, $\mathsf{G}_A$ or $\mathsf{G}_I$. The tiny vectors use $\mathsf{L} = 24$: the
    reports vector `lookup_anchor_not_recent` (master after v0.8.0) relies on it (an anchor 25 slots
    old is "one slot older than L"). The conformance fuzzer's protocol table (jam-fuzzing
    `fuzz-proto/README.md`, "Protocol Parameters", at commit `15f206d`) gives all eleven tiny values
    above, including $\mathsf{G}_A = 10{,}000{,}000$ and $\mathsf{G}_I = 50{,}000{,}000$, and the GP
    v0.8.1 block-import traces (davxy/jam-test-vectors at `af66762`) are made with them: with v0.8.1's
    full-chain 47,000,000 and 235,000,000 only 494 of their 1000 post-state roots match. -/
def Params.tiny : Params :=
  { Params.full with coreCount := 2, expungePeriod := 32, epochLen := 12, epochTailStart := 10,
                     maxBlockTickets := 3, rotationPeriod := 4, blockAccGas := 20000000,
                     packageRefGas := 1000000000, maxLookupAnchorAge := 24,
                     reportAccGas := 10000000, packageAuthGas := 50000000 }

/-- The conformance fuzzer's `fuzz` chain (a target selects it with `JAM_FUZZ_SPEC=fuzz`), as
    jam-conformance/jam-fuzzing PR 237, "[fuzz-proto] Shrink the fuzz spec" (commit `1b85472`,
    2026-12-07), sets it in `fuzz-proto/README.md`, "Protocol Parameters": the full chain with 17
    cores, epochs of 30 slots, tail start 25, rotation period 5, 4 tickets per extrinsic, an expunge
    period of 32, a lookup-anchor age $\mathsf{L} = 24$, $\mathsf{G}_T = 800{,}000{,}000$
    ($= \mathsf{G}_A \cdot \mathsf{C} + 1{,}000{,}000$), $\mathsf{G}_R = 5{,}875{,}000{,}000$,
    $\mathsf{G}_A = 47{,}000{,}000$ and $\mathsf{G}_I = 235{,}000{,}000$ (the last two the full
    chain's). "All the other parameters keep their `full` values." PR 237 replaced the first `fuzz`
    spec (issue 215, 2026-10-20, and PR 225, 2026-11-30: 85 cores, epochs of 60 slots, …) and made
    `fuzz` the fuzzer's default. Like `tiny`, this is test configuration, not the paper's constants.
    The README also gives the chain 51 genesis validators ($3\mathsf{C}$), resizable by designates
    to any size in $\{6, 9, \dots, 51\}$; the validator count is not a `fetch` parameter, so it is
    not a field here. -/
def Params.fuzz : Params :=
  { Params.full with coreCount := 17, epochLen := 30, epochTailStart := 25, rotationPeriod := 5,
                     maxBlockTickets := 4, expungePeriod := 32, maxLookupAnchorAge := 24,
                     blockAccGas := 800000000, packageRefGas := 5875000000 }

/-- $\mathcal{E}$ of the parameters as `fetch` case 0 returns them (GP Appendix B, $\Omega_Y$). -/
def Params.encode (c : Params) : List UInt8 :=
  let e := Codec.fixed
  e 8 c.itemDeposit ++ e 8 c.byteDeposit ++ e 8 c.baseDeposit ++ e 2 c.coreCount ++
    e 4 c.expungePeriod ++ e 4 c.epochLen ++ e 8 c.reportAccGas ++ e 8 c.packageAuthGas ++
    e 8 c.packageRefGas ++ e 8 c.blockAccGas ++ e 2 c.recentHistoryLen ++ e 2 c.maxPackageItems ++
    e 2 c.maxReportDeps ++ e 2 c.maxBlockTickets ++ e 4 c.maxLookupAnchorAge ++
    e 2 c.authPoolSize ++ e 2 c.slotSeconds ++ e 2 c.authQueueSize ++ e 2 c.rotationPeriod ++
    e 2 c.maxPackageXts ++ e 2 c.assuranceTimeout ++ e 4 c.maxAuthCodeSize ++
    e 4 c.maxInputSize ++ e 4 c.maxServiceCodeSize ++ e 4 c.maxPackageImports ++
    e 4 c.maxReportVarSize ++ e 4 c.memoSize ++ e 4 c.maxPackageExports ++ e 4 c.epochTailStart

end JAM
