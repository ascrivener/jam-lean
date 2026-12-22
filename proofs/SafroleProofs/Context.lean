import JAM.Safrole
import JAM.Auditing

/-!
# Separation of the Bandersnatch VRF contexts (GP v0.8.1 §6.4, §6.7, §17.3)

The VRF contexts under a validator's Bandersnatch key: of a ticket and its seal,
$\mathsf{X}_T \frown \eta \mathbin{+\!\!+} e$ (eqs. `ticketsextrinsic`, `ticketconditiontrue`;
`JAM.ticketContext`), of a fallback seal, $\mathsf{X}_F \frown \eta$ (eq. `ticketconditionfalse`),
of an entropy-source signature, $\mathsf{X}_E \frown y$ (eq. `vrfsigcheck`), and of an audit
signature, $\mathsf{X}_U \frown x$ ($s_0$ and $s_n(w)$, eqs. `initialaudit`, `latertranches`;
`JAM.Auditing.initialContext`, `JAM.Auditing.laterContext`). No two kinds ever coincide, and the
ticket context determines $(\eta, e)$ for $e < 256$. "jam_ticket_seal", "jam_fallback_seal",
"jam_entropy" and "jam_audit" first differ at octet 4 (`t`, `f`, `e`, `a`).
-/

namespace JAM.Safrole.Proofs
open JAM

/-- Two contexts whose prefixes differ at octet 4 never coincide, whatever follows. -/
theorem append_ne_of_octet4 {a b : List UInt8} (x y : List UInt8) (ha : 4 < a.length)
    (hb : 4 < b.length) (h : a[4]? ≠ b[4]?) : a ++ x ≠ b ++ y := by
  intro hab
  have h4 : (a ++ x)[4]? = (b ++ y)[4]? := congrArg (·[4]?) hab
  rw [List.getElem?_append_left ha, List.getElem?_append_left hb] at h4
  exact h h4

/-- Every $s_0$ context, $\mathsf{X}_U \frown \mathcal{Y}(\mathbf{H}_V)$ (eq. `initialaudit`), is an
audit context $\mathsf{X}_U \frown x$. -/
theorem initialContext_audit (c : Crypto) (vrfSig : List UInt8) :
    Auditing.initialContext c vrfSig = Auditing.Xaudit ++ c.bsOut vrfSig := rfl

/-- Every $s_n(w)$ context, $\mathsf{X}_U \frown \mathcal{Y}(\mathbf{H}_V) \frown \mathcal{H}(w)
\mathbin{+\!\!+} n$ (eq. `latertranches`), is an audit context $\mathsf{X}_U \frown x$. -/
theorem laterContext_audit (c : Crypto) (vrfSig : List UInt8) (w : WorkReport) (n : Nat) :
    Auditing.laterContext c vrfSig w n =
      Auditing.Xaudit ++ (c.bsOut vrfSig ++ Auditing.reportHash w ++ [UInt8.ofNat n]) := by
  simp [Auditing.laterContext, List.append_assoc]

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

theorem ticketContext_ne_audit (η x : List UInt8) (e : Nat) :
    ticketContext η e ≠ Auditing.Xaudit ++ x := by
  simp only [ticketContext, List.append_assoc]
  exact append_ne_of_octet4 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem fallback_ne_entropy (η y : List UInt8) : Xfallback ++ η ≠ Xentropy ++ y :=
  append_ne_of_octet4 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem fallback_ne_audit (η x : List UInt8) : Xfallback ++ η ≠ Auditing.Xaudit ++ x :=
  append_ne_of_octet4 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem entropy_ne_audit (y x : List UInt8) : Xentropy ++ y ≠ Auditing.Xaudit ++ x :=
  append_ne_of_octet4 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem ticketContext_eq_iff {η η' : List UInt8} {e e' : Fin 256} :
    ticketContext η e.val = ticketContext η' e'.val ↔ η = η' ∧ e = e' := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := ticketContext_injective e.isLt e'.isLt h
    exact ⟨h1, Fin.ext h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Context separation**, the lemma the reduction rests on: the ticket context determines
$(\eta, e)$, and the four kinds of context (ticket, fallback seal, entropy, audit) are pairwise
distinct. -/
theorem contextSeparation :
    (∀ η η' : List UInt8, ∀ e e' : Fin 256,
        ticketContext η e.val = ticketContext η' e'.val → η = η' ∧ e = e') ∧
    (∀ η η' : List UInt8, ∀ e : Nat, ticketContext η e ≠ Xfallback ++ η') ∧
    (∀ η y : List UInt8, ∀ e : Nat, ticketContext η e ≠ Xentropy ++ y) ∧
    (∀ η x : List UInt8, ∀ e : Nat, ticketContext η e ≠ Auditing.Xaudit ++ x) ∧
    (∀ η y : List UInt8, Xfallback ++ η ≠ Xentropy ++ y) ∧
    (∀ η x : List UInt8, Xfallback ++ η ≠ Auditing.Xaudit ++ x) ∧
    (∀ y x : List UInt8, Xentropy ++ y ≠ Auditing.Xaudit ++ x) :=
  ⟨fun _ _ _ _ h => ticketContext_eq_iff.mp h, ticketContext_ne_fallback,
    ticketContext_ne_entropy, ticketContext_ne_audit, fallback_ne_entropy, fallback_ne_audit,
    entropy_ne_audit⟩

end JAM.Safrole.Proofs
