import JAM.Safrole

/-!
# Separation of the Safrole VRF contexts (GP v0.8.1 §6.4, §6.7)

The VRF contexts of a ticket and its seal, $\mathsf{X}_T \frown \eta \mathbin{+\!\!+} e$
(eqs. `ticketsextrinsic`, `ticketconditiontrue`; `JAM.ticketContext`), of a fallback seal,
$\mathsf{X}_F \frown \eta$ (eq. `ticketconditionfalse`), and of an entropy-source signature,
$\mathsf{X}_E \frown y$ (eq. `vrfsigcheck`), never coincide, and the ticket context determines
$(\eta, e)$ for $e < 256$. "jam_ticket_seal", "jam_fallback_seal" and "jam_entropy" first differ
at octet 4.
-/

namespace JAM.Safrole.Proofs
open JAM

/-- $|\\mathsf{X}_T| = 15$. -/
theorem xticket_length : Xticket.length = 15 := by decide +kernel

/-- The ticket context determines $(\\eta, e)$ for entry indices below 256. -/
theorem ticketContext_injective {η η' : List UInt8} {e e' : Nat} (he : e < 256) (he' : e' < 256)
    (h : ticketContext η e = ticketContext η' e') : η = η' ∧ e = e' := by
  simp only [ticketContext, List.append_assoc, List.append_cancel_left_eq] at h
  obtain ⟨h1, h2⟩ := List.append_inj' h rfl
  refine ⟨h1, ?_⟩
  simp only [List.cons.injEq, and_true] at h2
  have := congrArg UInt8.toNat h2
  simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt he'] using this

theorem ticketContext_ne_fallback (η η' : List UInt8) (e : Nat) :
    ticketContext η e ≠ Xfallback ++ η' := by
  intro h
  have h4 := congrArg (·[4]?) h
  simp only [ticketContext, List.append_assoc] at h4
  rw [List.getElem?_append_left (by rw [xticket_length]; omega),
    List.getElem?_append_left (by decide +kernel)] at h4
  revert h4; decide +kernel

theorem ticketContext_ne_entropy (η y : List UInt8) (e : Nat) :
    ticketContext η e ≠ Xentropy ++ y := by
  intro h
  have h4 := congrArg (·[4]?) h
  simp only [ticketContext, List.append_assoc] at h4
  rw [List.getElem?_append_left (by rw [xticket_length]; omega),
    List.getElem?_append_left (by decide +kernel)] at h4
  revert h4; decide +kernel

theorem ticketContext_eq_iff {η η' : List UInt8} {e e' : Fin 256} :
    ticketContext η e.val = ticketContext η' e'.val ↔ η = η' ∧ e = e' := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := ticketContext_injective e.isLt e'.isLt h
    exact ⟨h1, Fin.ext h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Context separation**, the lemma the reduction rests on. -/
theorem contextSeparation :
    (∀ η η' : List UInt8, ∀ e e' : Fin 256,
        ticketContext η e.val = ticketContext η' e'.val → η = η' ∧ e = e') ∧
    (∀ η η' : List UInt8, ∀ e : Nat, ticketContext η e ≠ Xfallback ++ η') ∧
    (∀ η y : List UInt8, ∀ e : Nat, ticketContext η e ≠ Xentropy ++ y) :=
  ⟨fun _ _ _ _ h => ticketContext_eq_iff.mp h, ticketContext_ne_fallback,
    ticketContext_ne_entropy⟩

end JAM.Safrole.Proofs
