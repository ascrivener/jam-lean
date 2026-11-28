import VersoManual
import Companion.Source
import Companion.Paper
import JAM.History
import JAM.Beefy
import JAM.Model
import JamCrypto.Bls
import JAM.Safrole
import JAM.Theorems.Safrole

open Verso.Genre Manual
open Companion

set_option pp.rawOnError true

#doc (Manual) "§18 Beefy distribution" =>
%%%
tag := "beefy"
shortTitle := "§18 Beefy"
file := "beefy"
%%%

*In the paper:* {gpchapter}`sec:beefy`.

*In brief.* Beefy lets systems outside JAM check what JAM has finalized by checking signatures. For
each finalized block it imports, every validator signs, with the BLS part of its key, the latest
super-peak (a single hash committing to the whole range) of the Accumulation Output Log: a Merkle
mountain range, kept in the recent history ({ref "history"}[§7]), of the outputs that services yield
in accumulation ({ref "accumulation"}[§12]). BLS signatures can be aggregated, so many validators'
signatures can be combined into one concise proof of finality for a third-party system. The paper
fixes only what is signed, and defers the signature and aggregation scheme to an external
specification. The model defines what is signed and when a commitment is valid, against the BLS
verification of its crypto parameter.

§18 of GP v0.8.1 asks each validator, for every finalized block it imports, to make a BLS signature
on the BLS12-381 curve affirming the Keccak hash of the block's most recent Beefy MMR, and to publish
it with the signed material. These signatures can be aggregated into concise proofs of finality for
third-party systems; the paper defers the signing and aggregation scheme to an external
specification. The signed commitment of validator $`v` is

{gpeq "18.1"}

{gpeq "18.2"}

It signs, under the BLS component of the validator's key in the posterior active set $`\activeset'`, the
context string followed by the field $`\rh¬accoutlogsuperpeak` of the latest recent-history entry: the super-peak of the
Accumulation Output Log.

# The signed material
%%%
tag := "beefy-message"
%%%

The context string is {api}`JAM.Xbeefy`, the 9 octets of `jam_beefy` (the leading `$` is the
paper's mark for a string, not an octet; see {api}`JAM.contextString`):

{leanSource JAM.Xbeefy}

The material signed in eq. {eq}`18.1` is that string followed by the field $`b` of the last
recent-history entry. {api}`JAM.beefyMessage` takes $`\recenthistory` and returns `none` when it is empty,
where $`\text{last}` is undefined:

{leanSource JAM.beefyMessage}

*Which $`\recenthistory` (note v0.8.1-A72).* Eq. {eq}`18.1` writes $`\recenthistory` without a prime, beside the posterior
keys $`\activeset'`, while the prose asks for the hash of *the block's* most recent Beefy MMR. The model reads
$`\recenthistory` as the recent history after importing the finalized block, so that its last entry is the
block's own. On that history the material is $`\Xbeefy` followed by the super-peak of the posterior
Accumulation Output Log, $`\mathcal{M}_R(\recent'_B)` (eqs. {eq}`7.7`, {eq}`7.8`), whenever $`\Crecenthistorylen > 0`:

{leanSource JAM.beefyMessage_recentHistoryOf}

{example "beefy-message"}

# The commitment
%%%
tag := "beefy-commitment"
%%%

The paper defines $`\accoutcommitment{v}` as the signature a validator makes. The model has no secret keys, so it
states the commitment as a check: a signature is validator $`v`'s commitment when it is in
$`\blssignature{k}{m}` (§3.8.2) for $`k = (\activeset'_v)_\vk¬bls`, the BLS component of its key ({api}`JAM.ValidatorKey.bls`, eq. {eq}`6.12`),
and $`m` the material above. Membership is decided by the crypto parameter's `blsVerify` (see
{ref "bandersnatch-interface"}[the parameter `JAM.Crypto`]). The check fails when $`v` is not an index of
$`\activeset'` or $`\recenthistory` is empty:

{leanSource JAM.beefyCommitmentValid}

JamCrypto does not implement BLS yet, so the closed model's crypto, {api}`JAM.crypto`, rejects every
commitment for now; `docs/jamcrypto.md` records this caveat.

# The BLS signature and the readings chosen
%%%
tag := "beefy-readings"
%%%

The paper takes its BLS signatures "in the aggregatable form given by" ePrint 2022/1611. There a
secret key $`sk` has a double public key $`(sk \cdot g_1, sk \cdot g_2)`, one point in each source group, and
a signature on $`m` is $`\sigma = sk \cdot H(m)` in $`G_1`. {api}`JamCrypto.Bls.verify` implements membership in
$`\blssignature{k}{m}` from the paper, the ePrint and RFC 9380. Neither the paper nor the ePrint fixes
everything a verifier needs, so these readings are chosen, following w3f-bls 0.3.4, the ePrint's own
library, where it decides (Adam, 2026-11-28):

* *The hash to $`G_1` (note v0.8.1-A73).* RFC 9380's suite `BLS12381G1_XMD:SHA-256_SSWU_RO_` with the
  one-octet tag `0x01`, applied to the message prefixed with `BLS_SIG_BLS12381G1_XMD:SHA-256_SSWU_RO_POP_`.
* *The key's 144 octets (note v0.8.1-A74).* $`sk \cdot g_1` (48 octets) then $`sk \cdot g_2` (96 octets), each
  compressed as in zcash's BLS12-381 encoding.
* *What a signature is (note v0.8.1-A75).* $`\sigma` alone, 48 octets, accepted when
  $`e(\sigma, g_2) = e(H(m), sk \cdot g_2)`; the ePrint's randomised batching of its equations is replaced by
  checking each one.
* *Key validity (note v0.8.1-A76).* The two halves of the key must belong together,
  $`e(g_1, sk \cdot g_2) = e(sk \cdot g_1, g_2)`, both must lie in their prime-order subgroups, and no point may be
  the identity. The ePrint's proof of possession is not part of a validator key, so possession is
  assumed to have been established when the key was registered.

These are checked against signatures that w3f-bls 0.3.4 produces, and against the rejections the
readings imply (`JamCryptoTest/vectors/bls_w3f.txt`).

# Where the model implements it
%%%
tag := "beefy-map"
%%%

* *The signed material, $`\text{last}(\recenthistory)_{\rh¬accoutlogsuperpeak}`.* Accumulation's output root, the Keccak Merkle root of
  the encoded $`\theta'`, is appended to the Accumulation Output Log $`\recent_B` by the Merkle mountain range
  append $`\mathcal{A}` (eqs. {eq}`7.6`, {eq}`7.7`); the new recent-history entry records its super-peak, $`b = \mathcal{M}_R(\recent'_B)` (eq. {eq}`7.8`). This is
  {api}`JAM.accOutRoot` and {api}`JAM.recentHistoryOf`, in the {ref "history-belt"}[§7 chapter], with the mountain-range functions
  {api}`JAM.MMR.append` and {api}`JAM.MMR.superPeak` of {ref "merkle-mmr"}[Appendix E.2]; the field is `accRoot`
  of {api}`JAM.RecentBlock`. Keccak-256, $`\fnkeccak`, is in plain Lean ({ref "primitives-hashing"}[§3.8.1]).
* *The key, $`k_\vk¬bls`.* A validator key is 336 octets, and its BLS component is
  $`k_\vk¬bls = k_{64\dots+144}` (eq. {eq}`6.12`). The model keeps keys as octet sequences ({api}`JAM.ValidatorKey`) and carries
  the BLS component through the state unchanged. {api}`JAM.ValidatorKey.bls` extracts it for the
  commitment; the theorems' view {api}`JAM.ValidatorKey.View` names it too (field `bls`).

# Not modelled
%%%
tag := "beefy-not-modelled"
%%%

The model does not produce, publish, distribute or aggregate these signatures. Like the other parts
of the paper that describe node behaviour, this is outside the state transition, which is what the
model covers; no transition reads a Beefy commitment.
