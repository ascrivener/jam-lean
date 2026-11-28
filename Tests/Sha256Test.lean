import JAM.Sha256

/-!
# SHA-256 tests (`lake build Tests.Sha256Test`)

* The FIPS 180-2 Appendix B examples (the same messages as NIST's FIPS 180-4 example files):
  "abc" (one block, B.1), the 448-bit message (two blocks, B.2) and one million "a" (B.3), and the
  empty message.
* Against Python's `hashlib.sha256` for messages whose octet `i` is `(7i + 3) mod 256`, at the
  lengths around the 64-octet block and its 56-octet padding boundary.

Each `#guard` is evaluated when the file is elaborated, so building the module runs the tests.
-/

namespace JAM.Tests.Sha256
open JAM.Sha256

def msg (n : Nat) : List UInt8 := (List.range n).map fun i => UInt8.ofNat ((7 * i + 3) % 256)
def hex (b : List UInt8) : String :=
  String.join (b.map fun x => let d := "0123456789abcdef".toList; String.ofList [d[x.toNat / 16]!, d[x.toNat % 16]!])

#guard hex (hash []) == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard hex (hash "abc".toUTF8.toList) == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard hex (hash "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8.toList) == "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
#guard hex (hash (List.replicate 1000000 0x61)) == "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
#guard hex (hash (msg 55)) == "e7313d333c272e639f790978283f9eb392e843d0f29b7016828bb1daa4aac70b"
#guard hex (hash (msg 56)) == "4324d65f3c103567f5589c710bc08f8523f929a9272e3af36fc968e52abc6c27"
#guard hex (hash (msg 63)) == "81c80242132f230c3bd41b3e63bbcff16107339549214a99614ff26664625055"
#guard hex (hash (msg 64)) == "39e3d7b6b5d075d37d053ad89b24b41bef4f3c29760c84447cab3f3be1882241"
#guard hex (hash (msg 65)) == "aacca6ff74fdbb296d165a45cecfa04e5127bc008770fbbdd48006f2d2fae95e"
#guard hex (hash (msg 119)) == "9ce7368e4daf32341631b492e80359dc9f594b48453cd0dd5bf0b19279cc177e"
#guard hex (hash (msg 120)) == "7836b787757e95e58b3ca5aec90b1b004e8deba1e50e9675af9cabf1a13a04b5"
#guard hex (hash (msg 1000)) == "1e9bc38cbf860b9ec31918b065f9b52476c549a782e0e7990bed8ce3868d2371"

end JAM.Tests.Sha256
