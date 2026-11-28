import JAM.Beefy

/-!
# Beefy commitment checks (`lake build Tests.BeefyTest`)

Hand-built checks of GP v0.8.1 §18 (`JAM.Beefy`). There are no test vectors for §18. Each `#guard`
is evaluated when the file is elaborated, so building the module runs the tests.

The oracle (`oracle`): a BLS "signature" is `key ++ message`, so a check passes only when
`JAM.beefyCommitmentValid` hands `blsVerify` the right key component and the right message.
-/

namespace JAM.Tests.Beefy

open JAM

/-- The test crypto oracle described in the module docstring. -/
def oracle : Crypto where
  edVerify _ _ _ := false
  blsVerify key msg sig := sig == key ++ msg

/-- A 336-octet validator key whose four components are filled with `b`, `e`, `l` and `m`. -/
def key (b e l m : UInt8) : ValidatorKey :=
  List.replicate 32 b ++ List.replicate 32 e ++ List.replicate 144 l ++ List.replicate 128 m

def kappa' : List ValidatorKey := [key 1 2 3 4, key 5 6 7 8]

def entry (root : List UInt8) : RecentBlock :=
  { headerHash := [], stateRoot := [], accRoot := root, slot := 0, reported := {} }

def history : List RecentBlock := [entry (List.replicate 32 0xaa), entry (List.replicate 32 0xbb)]

/-- The material is `$jam_beefy` (without the `$`) followed by the last entry's super-peak. -/
def msg : List UInt8 := "jam_beefy".toUTF8.toList ++ List.replicate 32 0xbb

-- The BLS component is octets 64..208 of the key (GP eq. 6.12).
#guard (key 1 2 3 4).bls = List.replicate 144 3
#guard beefyMessage history = some msg
#guard beefyMessage [] = none

-- Validator 1 signs with its own BLS key, on the material of the last entry.
#guard beefyCommitmentValid oracle kappa' 1 history (List.replicate 144 7 ++ msg)
-- Another validator's key, the Ed25519 component, or an earlier entry's root: rejected.
#guard !beefyCommitmentValid oracle kappa' 0 history (List.replicate 144 7 ++ msg)
#guard !beefyCommitmentValid oracle kappa' 1 history (List.replicate 32 6 ++ msg)
#guard !beefyCommitmentValid oracle kappa' 1 history
  (List.replicate 144 7 ++ "jam_beefy".toUTF8.toList ++ List.replicate 32 0xaa)
-- No validator 2, or an empty history: rejected.
#guard !beefyCommitmentValid oracle kappa' 2 history (List.replicate 144 7 ++ msg)
#guard !beefyCommitmentValid oracle kappa' 1 [] (List.replicate 144 7)
-- The default `blsVerify` rejects everything.
#guard !beefyCommitmentValid { edVerify := fun _ _ _ => false } kappa' 1 history (List.replicate 144 7 ++ msg)

end JAM.Tests.Beefy
