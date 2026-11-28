import JAM.History
import JAM.Crypto
import JAM.Safrole

/-!
# Beefy distribution (GP v0.8.1 §18, `sec:beefy`)

For each finalized block it imports, a validator makes a BLS signature over the context string
$\mathsf{X}_B$ followed by the latest accumulation-output super-peak of the recent history
(eq. 18.1, `accoutsignedcommitment`):

$$\mathbf{F}_v \equiv \overset{\mathrm{BLS}}{\mathcal{S}}_{\kappa'_v{}_{\mathrm{bls}}}\big(\mathsf{X}_B \frown \mathrm{last}(\beta_H)_b\big), \qquad \mathsf{X}_B = \mathtt{\$jam\_beefy}$$

This module defines the context string (eq. 18.2), the signed material, and the commitment's
validity against the crypto parameter's BLS verification `JAM.Crypto.blsVerify`
(`JAM.beefyCommitmentValid`). Producing, distributing and aggregating these signatures is node
behaviour outside the state transition, and no transition reads them.
-/

namespace JAM

/-- $\mathsf{X}_B$ = `$jam_beefy` (GP v0.8.1 eq. 18.2, also listed in the paper's definitions
    section): the context string of the Beefy commitment of eq. 18.1. -/
def Xbeefy : List UInt8 := contextString "$jam_beefy"

#guard Xbeefy = "jam_beefy".toUTF8.toList

/-- The material signed in the Beefy commitment, $\mathsf{X}_B \frown \mathrm{last}(\beta_H)_b$
    (GP v0.8.1 eq. 18.1): the context string followed by the field $b$ of the last recent-history
    entry, which is the super-peak $\mathcal{M}_R(\beta'_B)$ of the Accumulation Output Log recorded
    when that entry was made (eq. 7.8, `recenthistorydef`; `JAM.recentHistoryOf`). `none` when
    $\beta_H$ is empty, where $\mathrm{last}$ is undefined.

    Which $\beta_H$: eq. 18.1 writes $\beta_H$ unprimed beside the posterior keys $\kappa'$, and the
    paper's prose asks for the hash of *the block's* most recent Beefy MMR. We read $\beta_H$ as the
    recent history of the state after importing the finalized block, so that its last entry is the
    block's own (see `JAM.beefyMessage_recentHistoryOf`; note v0.8.1-A72). The function takes $\beta_H$ as an argument
    and does not fix this choice. -/
def beefyMessage (history : List RecentBlock) : Option (List UInt8) :=
  history.getLast?.map fun b => Xbeefy ++ b.accRoot

/-- On the recent history that block import produces (GP v0.8.1 §7, `JAM.recentHistoryOf`), the
    Beefy material of eq. 18.1 is $\mathsf{X}_B$ followed by the super-peak of the posterior
    Accumulation Output Log, $\mathcal{M}_R(\mathcal{A}(\beta_B, \mathcal{M}_B(\mathbf{s}, \mathcal{H}_K), \mathcal{H}_K))$
    (eqs. 7.7 and 7.8), whenever $\mathsf{H} > 0$. -/
theorem beefyMessage_recentHistoryOf (params : Params) (hH : 0 < params.recentHistoryLen)
    (dagger : List RecentBlock) (beltPre : MMR) (i : HistoryInput) :
    beefyMessage (recentHistoryOf params dagger beltPre i).history =
      some (Xbeefy ++ MMR.superPeak (MMR.append Keccak.keccak256 beltPre i.accRoot)) := by
  simp only [beefyMessage, recentHistoryOf, List.getLast?_drop, List.length_append,
    List.length_singleton, List.getLast?_append, List.getLast?_singleton]
  split
  · omega
  · rfl

/-- $s = \mathbf{F}_v$ (GP v0.8.1 eq. 18.1): $s$ is a valid Beefy commitment of validator $v$, that
    is a BLS signature, under the BLS component $(\kappa'_v)_l$ of its key (GP eq. 6.12), on
    $\mathsf{X}_B \frown \mathrm{last}(\beta_H)_b$ (`JAM.beefyMessage`). The paper defines
    $\mathbf{F}_v$ as the signature $\overset{\mathrm{BLS}}{\mathcal{S}}_k(m)$ a validator makes; the model, which has no
    secret keys, states it as membership in $\blssignature{k}{m}$ (GP §3.8.2), decided by the crypto
    parameter's `blsVerify`. False when $v$ is not an index of $\kappa'$ or $\beta_H$ is empty.
    For which $\beta_H$ to pass, see `JAM.beefyMessage` (note v0.8.1-A72). -/
def beefyCommitmentValid (c : Crypto) (kappa' : List ValidatorKey) (v : Nat)
    (history : List RecentBlock) (sig : List UInt8) : Bool :=
  match kappa'[v]?, beefyMessage history with
  | some k, some m => c.blsVerify k.bls m sig
  | _, _ => false

end JAM
