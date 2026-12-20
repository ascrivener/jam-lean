import JAM.Theorems.Security.RoundUsed

/-!
# Isolation and accounting for a block's accumulation $\Delta_+$ (GP v0.8.1 eq. `accseq`)

$\Delta_+$ runs parallel rounds $\Delta_*$ one after another. The facts of one round
(`RoundUsed.lean`, `RoundFunds.lean`) chain over the rounds, with room in the public id range for
the gas all rounds used:

* `accSeq_hpart`: the transfers a round gets satisfy `hpart` of `accPar_conserves`;
* `accSeq_size`: the accounts grow by at most one per $\mathsf{M}_N$ of gas used;
* `accSeq_origin`: every account afterwards is one from before, with its creation slot and parent,
  or a new account created in this slot by a service that acts in some round (`BlockActive`);
* `accSeq_isolation`: an account whose service and effective supervisor act in no round is kept,
  with at most preimages provided;
* `accSeq_no_mint`: the total funds afterwards are at most those before plus the incoming
  transfers.
-/

namespace JAM.Security

open PVM

theorem effectiveSupervisor_ne {d : Accounts} {k : Nat} (h : effectiveSupervisor d k ≠ k) :
    d.contains (effectiveSupervisor d k) = true := by
  obtain ⟨a, b, -, -, hb, -⟩ := effectiveSupervisor_eq rfl (Ne.symm h)
  exact contains_of_get? hb

/-- What $\Delta_+$'s partition $T$ (eq. `accseq`) guarantees of the transfers it lets through
    ($\mathbf{t}^!$): a destination is its own effective supervisor, or its effective supervisor
    is not accumulated this round (not in `s`, not a destination of $\mathbf{t}^!$). -/
theorem partitionXfers_bang (s : List Nat) (d : Accounts) (t : List DeferredTransfer) (i : List Nat) :
    (∀ x ∈ (partitionXfers s d t i).1, effectiveSupervisor d x.dest = x.dest ∨
      (effectiveSupervisor d x.dest ∉ s ∧ effectiveSupervisor d x.dest ∉ i ∧
        ∀ y ∈ (partitionXfers s d t i).1, y.dest ≠ effectiveSupervisor d x.dest)) ∧
    (∀ y ∈ (partitionXfers s d t i).1, ∀ z ∈ i, z ≠ y.dest → effectiveSupervisor d z ≠ y.dest) := by
  induction t generalizing i with
  | nil => simp [partitionXfers]
  | cons x ts ih =>
    simp only [partitionXfers]
    split
    · rename_i h
      simp only [h, Bool.true_or, ↓reduceIte]
      exact ih i
    · rename_i h
      have hq1 : d.contains x.dest = true → effectiveSupervisor d x.dest ≠ x.dest →
          effectiveSupervisor d x.dest ∉ s ∧ effectiveSupervisor d x.dest ∉ i := by
        intro hc hne
        constructor <;> intro hm <;> apply h <;> simp [hc, hm, hne]
      have hq2 : ∀ z ∈ i, z ≠ x.dest → effectiveSupervisor d z ≠ x.dest := by
        intro z hz hzx hez
        apply h
        simp only [Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨z, hz, by simp [hzx, hez]⟩
      have hif : ((false || !d.contains x.dest) = true) ↔ d.contains x.dest = false := by simp
      simp only [show ((d.contains x.dest && (s.contains (effectiveSupervisor d x.dest) ||
          i.contains (effectiveSupervisor d x.dest)) && effectiveSupervisor d x.dest != x.dest ||
          i.any fun z => z != x.dest && effectiveSupervisor d z == x.dest) = false) from
            Bool.eq_false_iff.2 h]
      generalize hi' : (if (false || !d.contains x.dest) = true then i else x.dest :: i) = i'
      have hii' : ∀ z ∈ i, z ∈ i' := by
        intro z hz; rw [← hi']; split
        · exact hz
        · exact .tail _ hz
      have hxi' : d.contains x.dest = true → x.dest ∈ i' := by
        intro hc; rw [← hi']; split
        · rename_i hh; simp [hc] at hh
        · exact .head _
      obtain ⟨ih1, ih2⟩ := ih i'
      simp only [List.mem_cons]
      refine ⟨fun y hy => ?_, fun y hy z hz hzy => ?_⟩
      · rcases hy with rfl | hy
        · by_cases hne : effectiveSupervisor d y.dest = y.dest
          · exact .inl hne
          · have hc : d.contains y.dest = true := by
              cases hc : d.contains y.dest
              · exfalso; apply hne; unfold effectiveSupervisor
                rw [contains_eq] at hc
                cases hg : d.get? y.dest with
                | none => rfl
                | some _ => rw [hg] at hc; cases hc
              · rfl
            obtain ⟨h1, h2⟩ := hq1 hc hne
            refine .inr ⟨h1, h2, fun w hw => ?_⟩
            rcases hw with rfl | hw
            · exact Ne.symm hne
            · intro hwe
              exact ih2 w hw y.dest (hxi' hc) (fun h' => hne (h' ▸ hwe.symm)) hwe.symm
        · rcases ih1 y hy with h1 | ⟨h1, h2, h3⟩
          · exact .inl h1
          · refine .inr ⟨h1, fun hm => h2 (hii' _ hm), fun w hw => ?_⟩
            rcases hw with rfl | hw
            · intro hwe
              by_cases hc : d.contains w.dest = true
              · exact h2 (hwe ▸ hxi' hc)
              · have : d.contains (effectiveSupervisor d y.dest) = true := by
                  by_cases hne : effectiveSupervisor d y.dest = y.dest
                  · exact absurd (hne ▸ h3 y (by exact hy)) (fun h => h rfl)
                  · exact effectiveSupervisor_ne hne
                rw [← hwe] at this; exact hc this
            · exact h3 w hw
      · rcases hy with rfl | hy
        · exact hq2 z hz hzy
        · exact ih2 y hy z (hii' z hz) hzy

/-- `hpart` of `accPar_conserves` holds for the transfers $\Delta_+$ lets through. -/
theorem accSeq_hpart (d : Accounts) (r : List WorkReport) (f : Std.ExtTreeMap Nat Nat)
    (t : List DeferredTransfer) :
    let tBang := (partitionXfers ((r.flatMap fun w => w.digests.map (·.service)) ++ f.keys) d t []).1
    ∀ x ∈ tBang, effectiveSupervisor d x.dest = x.dest ∨
      effectiveSupervisor d x.dest ∉ roundServices tBang r f := by
  intro tBang x hx
  rcases (partitionXfers_bang _ d t []).1 x hx with h | ⟨h1, -, h3⟩
  · exact .inl h
  · refine .inr fun hm => ?_
    rw [mem_roundServices] at hm
    rcases hm with ⟨w, hw, dg, hdg, hs⟩ | hf | ⟨y, hy, hyd⟩
    · apply h1; rw [← hs]
      simp only [List.mem_append, List.mem_flatMap, List.mem_map]
      exact .inl ⟨w, hw, dg, hdg, rfl⟩
    · apply h1
      simp only [List.mem_append]
      exact .inr (Std.ExtTreeMap.mem_keys.2 hf)
    · exact h3 y hy hyd

/-! ## One step of $\Delta_+$ -/

theorem bind_ok' {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {r : β}
    (h : (m >>= f) = .ok r) : ∃ a, m = .ok a ∧ f a = .ok r := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem accSeq_ok {params : Params} {entropy : List UInt8} {slot fuel : Nat} {g : Int}
    {t : List DeferredTransfer} {r : List WorkReport} {e : PartialState} {f : Std.ExtTreeMap Nat Nat}
    {n : Nat} {e' : PartialState} {b : List (Nat × List UInt8)} {u : List (Nat × Nat)}
    {tD : List DeferredTransfer}
    (h : accSeq params entropy slot fuel g t r e f = .ok (n, e', b, u, tD)) :
    (n = 0 ∧ e' = e ∧ u = [] ∧ tD = []) ∨
    ∃ fuel' i tBang tQ eStar tStar bStar uStar j b' u' tD' g',
      fuel = fuel' + 1 ∧
      partitionXfers (((r.take i).flatMap fun w => w.digests.map (·.service)) ++ f.keys)
        e.accounts t [] = (tBang, tQ) ∧
      accPar params entropy slot e tBang (r.take i) f = .ok (eStar, tStar, bStar, uStar) ∧
      accSeq params entropy slot fuel' g' (tQ ++ tStar) (r.drop i) eStar ∅ = .ok (j, e', b', u', tD') ∧
      n = i + j ∧ u = uStar ++ u' ∧ tD = tBang ++ tD' := by
  cases fuel with
  | zero => simp [accSeq] at h
  | succ fuel =>
    unfold accSeq at h
    dsimp only at h
    generalize hp : partitionXfers _ e.accounts t [] = p at h
    obtain ⟨tBang, tQ⟩ := p
    dsimp only at h
    split at h
    · cases h; exact .inl ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨⟨eStar, tStar, bStar, uStar⟩, h1, h⟩ := bind_ok' h
      obtain ⟨⟨j, e2, b', u', tD'⟩, h2, h⟩ := bind_ok' h
      cases h
      exact .inr ⟨fuel, _, tBang, tQ, eStar, tStar, bStar, uStar, j, b', u', tD', _, rfl, hp, h1, h2,
        rfl, rfl, rfl⟩

/-! ## The services that act in some round -/

/-- $s$ acts in some round of $\Delta_+$ with outcome $(n, \mathbf{u}, \mathbf{t})$ on reports
    $\mathbf{r}$: it has a work digest in the first $n$ reports, receives one of the transfers
    $\mathbf{t}$, or used gas in some round. These are the services in the block's statistics
    (eq. 12.29). -/
def BlockActive (r : List WorkReport) (n : Nat) (t : List DeferredTransfer) (u : List (Nat × Nat))
    (s : Nat) : Prop :=
  (∃ w ∈ r.take n, ∃ d ∈ w.digests, d.service = s) ∨ (∃ x ∈ t, x.dest = s) ∨
    (∃ p ∈ u, p.1 = s ∧ 0 < p.2)

theorem take_add_mem {r : List WorkReport} {i j : Nat} {w : WorkReport} (h : w ∈ r.take i) :
    w ∈ r.take (i + j) := by
  rw [List.take_add]; exact List.mem_append_left _ h

theorem BlockActive.of_round {params : Params} {entropy : List UInt8} {slot : Nat}
    {e : PartialState} {tBang : List DeferredTransfer} {r : List WorkReport} {i j : Nat}
    {f : Std.ExtTreeMap Nat Nat} {eStar : PartialState} {tStar : List DeferredTransfer}
    {bStar : List (Nat × List UInt8)} {uStar u' : List (Nat × Nat)} {tD' : List DeferredTransfer}
    (h : accPar params entropy slot e tBang (r.take i) f = .ok (eStar, tStar, bStar, uStar)) {s : Nat}
    (hs : RoundActive params entropy slot e tBang (r.take i) f s) :
    BlockActive r (i + j) (tBang ++ tD') (uStar ++ u') s := by
  obtain ⟨hss, hw | hx | hg⟩ := hs
  · obtain ⟨w, hw, d, hd, hds⟩ := hw
    exact .inl ⟨w, take_add_mem hw, d, hd, hds⟩
  · obtain ⟨x, hx, hxs⟩ := hx
    exact .inr (.inl ⟨x, List.mem_append_left _ hx, hxs⟩)
  · refine .inr (.inr ⟨(s, (roundAcc params entropy slot e tBang (r.take i) f s).gasUsed), ?_, rfl, hg⟩)
    rw [accPar_u h]
    exact List.mem_append_left _ (List.mem_map.2 ⟨s, hss, rfl⟩)

theorem BlockActive.of_rest {r : List WorkReport} {i j : Nat} {tBang tD' : List DeferredTransfer}
    {uStar u' : List (Nat × Nat)} {s : Nat} (hs : BlockActive (r.drop i) j tD' u' s) :
    BlockActive r (i + j) (tBang ++ tD') (uStar ++ u') s := by
  rcases hs with ⟨w, hw, d, hd, hds⟩ | ⟨x, hx, hxs⟩ | ⟨p, hp, hps⟩
  · refine .inl ⟨w, ?_, d, hd, hds⟩
    rw [List.take_add]; exact List.mem_append_right _ hw
  · exact .inr (.inl ⟨x, List.mem_append_right _ hx, hxs⟩)
  · exact .inr (.inr ⟨p, List.mem_append_right _ hp, hps⟩)

/-! ## Room, size and origin over the rounds -/

theorem usedSum_append (a b : List (Nat × Nat)) :
    ((a ++ b).map (·.2)).sum = (a.map (·.2)).sum + (b.map (·.2)).sum := by
  rw [List.map_append, List.sum_append]

/-- **The accounts grow by at most one per $\mathsf{M}_N$ of gas used** over $\Delta_+$. -/
theorem accSeq_size {params : Params} {entropy : List UInt8} {slot : Nat} :
    ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
      (f : Std.ExtTreeMap Nat Nat) (n : Nat) (e' : PartialState) (b : List (Nat × List UInt8))
      (u : List (Nat × Nat)) (tD : List DeferredTransfer),
    accSeq params entropy slot fuel g t r e f = .ok (n, e', b, u, tD) →
    IdRoom e.accounts.size ((u.map (·.2)).sum) →
    e'.accounts.size ≤ e.accounts.size + (u.map (·.2)).sum / Constants.CgasN := by
  intro fuel
  induction fuel with
  | zero => intro g t r e f n e' b u tD h; simp [accSeq] at h
  | succ fuel ih =>
    intro g t r e f n e' b u tD h hroom
    rcases accSeq_ok h with ⟨-, rfl, rfl, -⟩ | ⟨fuel', i, tBang, tQ, eStar, tStar, bStar, uStar, j, b',
      u', tD', g', hf, -, h1, h2, -, rfl, -⟩
    · exact Nat.le_add_right _ _
    · cases hf
      rw [usedSum_append] at hroom ⊢
      have hr1 : IdRoom e.accounts.size (roundUsed params entropy slot e tBang (r.take i) f) := by
        rw [roundUsed_eq h1]; exact hroom.mono (Nat.le_add_right _ _)
      have hs1 := accPar_size h1 hr1
      rw [roundUsed_eq h1] at hs1
      have hd := Nat.div_add_div_le_add_div (x := (uStar.map (·.2)).sum) (y := (u'.map (·.2)).sum)
        (z := Constants.CgasN)
      have hr2 : IdRoom eStar.accounts.size ((u'.map (·.2)).sum) := by
        unfold IdRoom at hroom ⊢; omega
      have := ih g' _ _ _ _ j e' b' u' tD' h2 hr2
      omega

/-- **Where each account after $\Delta_+$ comes from**: the account at the same id before, with its
    creation slot and parent, or a new account created in this slot by a service that acts in some
    round. -/
theorem accSeq_origin {params : Params} {entropy : List UInt8} {slot : Nat} :
    ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
      (f : Std.ExtTreeMap Nat Nat) (n : Nat) (e' : PartialState) (b : List (Nat × List UInt8))
      (u : List (Nat × Nat)) (tD : List DeferredTransfer),
    accSeq params entropy slot fuel g t r e f = .ok (n, e', b, u, tD) →
    IdRoom e.accounts.size ((u.map (·.2)).sum) →
    ∀ k a', e'.accounts.get? k = some a' →
      (∃ a, e.accounts.get? k = some a ∧ a'.created = a.created ∧ a'.parent = a.parent) ∨
        (a'.created = slot ∧ ∃ s, BlockActive r n tD u s ∧ a'.parent = s) := by
  intro fuel
  induction fuel with
  | zero => intro g t r e f n e' b u tD h; simp [accSeq] at h
  | succ fuel ih =>
    intro g t r e f n e' b u tD h hroom k a' ha'
    rcases accSeq_ok h with ⟨-, rfl, -, -⟩ | ⟨fuel', i, tBang, tQ, eStar, tStar, bStar, uStar, j, b',
      u', tD', g', hf, -, h1, h2, rfl, rfl, rfl⟩
    · exact .inl ⟨a', ha', rfl, rfl⟩
    · cases hf
      rw [usedSum_append] at hroom
      have hr1 : IdRoom e.accounts.size (roundUsed params entropy slot e tBang (r.take i) f) := by
        rw [roundUsed_eq h1]; exact hroom.mono (Nat.le_add_right _ _)
      have hs1 := accPar_size h1 hr1
      rw [roundUsed_eq h1] at hs1
      have hd := Nat.div_add_div_le_add_div (x := (uStar.map (·.2)).sum) (y := (u'.map (·.2)).sum)
        (z := Constants.CgasN)
      have hr2 : IdRoom eStar.accounts.size ((u'.map (·.2)).sum) := by
        unfold IdRoom at hroom ⊢; omega
      rcases ih g' _ _ _ _ j e' b' u' tD' h2 hr2 k a' ha' with ⟨a1, h0, hc, hp⟩ | ⟨hc, s, hs, hp⟩
      · rcases accPar_origin h1 hr1 k a1 h0 with ⟨a2, h3, hc', hp'⟩ | ⟨hc', s, hs, hp'⟩
        · exact .inl ⟨a2, h3, hc.trans hc', hp.trans hp'⟩
        · exact .inr ⟨hc.trans hc', s, BlockActive.of_round h1 hs, hp.trans hp'⟩
      · exact .inr ⟨hc, s, BlockActive.of_rest hs, hp⟩

/-! ## Isolation over the rounds -/

theorem Provided.trans {slot : Nat} {a b c : ServiceAccount} (h1 : Provided slot a b)
    (h2 : Provided slot b c) : Provided slot a c := by
  induction h2 with
  | refl => exact h1
  | step i _ hr ih => exact .step i ih hr

theorem Provided.sup {slot : Nat} {a b : ServiceAccount} (h : Provided slot a b) :
    b.supervisor = a.supervisor ∧ b.supervisorCreated = a.supervisorCreated := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | step i _ _ ih =>
    rw [← ih.1, ← ih.2]; unfold provideOne ServiceAccount.requestSet; exact ⟨rfl, rfl⟩

/-- After a round, an account kept with at most preimages provided, whose recorded supervisor slot
    is not this slot, has the same effective supervisor, or is its own: the account at its
    supervisor's id is the one from before (same creation slot), or a new one created in this slot,
    or none. -/
theorem eff_round {params : Params} {entropy : List UInt8} {slot : Nat} {e : PartialState}
    {t : List DeferredTransfer} {r : List WorkReport} {f : Std.ExtTreeMap Nat Nat}
    {st : PartialState} {t' : List DeferredTransfer} {b : List (Nat × List UInt8)}
    {u : List (Nat × Nat)}
    (h : accPar params entropy slot e t r f = .ok (st, t', b, u))
    (hroom : IdRoom e.accounts.size (roundUsed params entropy slot e t r f))
    {k : Nat} {a a' : ServiceAccount} (ha : e.accounts.get? k = some a)
    (ha' : st.accounts.get? k = some a') (hP : Provided slot a a') (hsc : a.supervisorCreated ≠ slot) :
    effectiveSupervisor st.accounts k = effectiveSupervisor e.accounts k ∨
      effectiveSupervisor st.accounts k = k := by
  obtain ⟨hsu, hsc'⟩ := hP.sup
  unfold effectiveSupervisor
  rw [ha, ha']
  dsimp only
  rw [hsu, hsc']
  cases hb : st.accounts.get? a.supervisor with
  | none => exact .inr rfl
  | some b' =>
    dsimp only
    rcases accPar_origin h hroom _ b' hb with ⟨b0, hb0, hc, -⟩ | ⟨hc, -⟩
    · rw [hb0]; dsimp only; rw [hc]; exact .inl rfl
    · right
      have : ¬ b'.created = a.supervisorCreated := fun hh => hsc (hh.symm.trans hc)
      simp only [this, ↓reduceIte]

/-- **Isolation over $\Delta_+$**: an account whose service and effective supervisor act in no round,
    and whose recorded supervisor creation slot is not this slot, is kept, with at most preimages
    provided to its requests. -/
theorem accSeq_isolation {params : Params} {entropy : List UInt8} {slot : Nat} :
    ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
      (f : Std.ExtTreeMap Nat Nat) (n : Nat) (e' : PartialState) (b : List (Nat × List UInt8))
      (u : List (Nat × Nat)) (tD : List DeferredTransfer),
    accSeq params entropy slot fuel g t r e f = .ok (n, e', b, u, tD) →
    IdRoom e.accounts.size ((u.map (·.2)).sum) →
    ∀ k a, e.accounts.get? k = some a → a.supervisorCreated ≠ slot →
      ¬ BlockActive r n tD u k → ¬ BlockActive r n tD u (effectiveSupervisor e.accounts k) →
      ∃ a', e'.accounts.get? k = some a' ∧ Provided slot a a' := by
  intro fuel
  induction fuel with
  | zero => intro g t r e f n e' b u tD h; simp [accSeq] at h
  | succ fuel ih =>
    intro g t r e f n e' b u tD h hroom k a ha hsc hk hE
    rcases accSeq_ok h with ⟨-, rfl, -, -⟩ | ⟨fuel', i, tBang, tQ, eStar, tStar, bStar, uStar, j, b',
      u', tD', g', hf, -, h1, h2, rfl, rfl, rfl⟩
    · exact ⟨a, ha, .refl a⟩
    · cases hf
      rw [usedSum_append] at hroom
      have hr1 : IdRoom e.accounts.size (roundUsed params entropy slot e tBang (r.take i) f) := by
        rw [roundUsed_eq h1]; exact hroom.mono (Nat.le_add_right _ _)
      have hs1 := accPar_size h1 hr1
      rw [roundUsed_eq h1] at hs1
      have hd := Nat.div_add_div_le_add_div (x := (uStar.map (·.2)).sum) (y := (u'.map (·.2)).sum)
        (z := Constants.CgasN)
      have hr2 : IdRoom eStar.accounts.size ((u'.map (·.2)).sum) := by
        unfold IdRoom at hroom ⊢; omega
      -- the first round keeps k, with at most preimages provided
      obtain ⟨a1, ha1, hP1⟩ : ∃ a1, eStar.accounts.get? k = some a1 ∧ Provided slot a a1 := by
        rcases accPar_isolation_active h1 hr1 k with h0 | ⟨s, hs, hsup⟩ | ⟨a0, a1, h0, h3, hP⟩ |
          ⟨h0, -⟩
        · exact ⟨a, h0.trans ha, .refl a⟩
        · rcases hsup with rfl | hsup
          · exact absurd (BlockActive.of_round h1 hs) hk
          · exact absurd (hsup ▸ BlockActive.of_round h1 hs) hE
        · rw [ha] at h0; cases h0; exact ⟨a1, h3, hP⟩
        · rw [ha] at h0; cases h0
      have hsc1 : a1.supervisorCreated ≠ slot := by rw [hP1.sup.2]; exact hsc
      have hk1 : ¬ BlockActive (r.drop i) j tD' u' k := fun hh => hk (BlockActive.of_rest hh)
      have hE1 : ¬ BlockActive (r.drop i) j tD' u' (effectiveSupervisor eStar.accounts k) := by
        intro hh
        rcases eff_round h1 hr1 ha ha1 hP1 hsc with he | he <;> rw [he] at hh
        · exact hE (BlockActive.of_rest hh)
        · exact hk (BlockActive.of_rest hh)
      obtain ⟨a2, ha2, hP2⟩ := ih g' _ _ _ _ j e' b' u' tD' h2 hr2 k a1 ha1 hsc1 hk1 hE1
      exact ⟨a2, ha2, hP1.trans hP2⟩

/-! ## Funds over the rounds -/

theorem partitionXfers_sum (s : List Nat) (d : Accounts) :
    ∀ (t : List DeferredTransfer) (i : List Nat),
      xferSum (partitionXfers s d t i).1 + xferSum (partitionXfers s d t i).2 = xferSum t := by
  intro t
  induction t with
  | nil => intro i; rfl
  | cons x ts ih =>
    intro i
    simp only [partitionXfers]
    split
    · rename_i h
      simp only [h, Bool.true_or, ↓reduceIte]
      have := ih i
      simp only [xferSum, List.map_cons, List.sum_cons] at this ⊢
      omega
    · rename_i h
      simp only [Bool.eq_false_iff.2 h]
      generalize (if (false || !d.contains x.dest) = true then i else x.dest :: i) = i'
      have := ih i'
      simp only [xferSum, List.map_cons, List.sum_cons] at this ⊢
      omega

theorem xferSum_filter_le (p : DeferredTransfer → Bool) (t : List DeferredTransfer) :
    xferSum (t.filter p) ≤ xferSum t := sum_map_filter_le t p (·.amount)

/-- **$\Delta_+$ creates no funds**: the total funds afterwards are at most the total before plus
    the amounts of the incoming transfers $\mathbf{t}$. -/
theorem accSeq_no_mint {params : Params} {entropy : List UInt8} {slot : Nat} :
    ∀ (fuel : Nat) (g : Int) (t : List DeferredTransfer) (r : List WorkReport) (e : PartialState)
      (f : Std.ExtTreeMap Nat Nat) (n : Nat) (e' : PartialState) (b : List (Nat × List UInt8))
      (u : List (Nat × Nat)) (tD : List DeferredTransfer),
    accSeq params entropy slot fuel g t r e f = .ok (n, e', b, u, tD) →
    IdRoom e.accounts.size ((u.map (·.2)).sum) →
    totalBalance e'.accounts ≤ totalBalance e.accounts + xferSum t := by
  intro fuel
  induction fuel with
  | zero => intro g t r e f n e' b u tD h; simp [accSeq] at h
  | succ fuel ih =>
    intro g t r e f n e' b u tD h hroom
    rcases accSeq_ok h with ⟨-, rfl, -, -⟩ | ⟨fuel', i, tBang, tQ, eStar, tStar, bStar, uStar, j, b',
      u', tD', g', hf, hp, h1, h2, -, rfl, -⟩
    · exact Nat.le_add_right _ _
    · cases hf
      rw [usedSum_append] at hroom
      have hr1 : IdRoom e.accounts.size (roundUsed params entropy slot e tBang (r.take i) f) := by
        rw [roundUsed_eq h1]; exact hroom.mono (Nat.le_add_right _ _)
      have hs1 := accPar_size h1 hr1
      rw [roundUsed_eq h1] at hs1
      have hd := Nat.div_add_div_le_add_div (x := (uStar.map (·.2)).sum) (y := (u'.map (·.2)).sum)
        (z := Constants.CgasN)
      have hr2 : IdRoom eStar.accounts.size ((u'.map (·.2)).sum) := by
        unfold IdRoom at hroom ⊢; omega
      have hpart := accSeq_hpart e.accounts (r.take i) f t
      simp only [hp] at hpart
      have hc := accPar_conserves_room h1 (.inr hr1) hpart
      have hle := xferSum_filter_le (e.accounts.contains ·.dest) tBang
      have hsum := partitionXfers_sum (((r.take i).flatMap fun w => w.digests.map (·.service)) ++ f.keys)
        e.accounts t []
      rw [hp] at hsum
      have := ih g' _ _ _ _ j e' b' u' tD' h2 hr2
      simp only [xferSum, List.map_append, List.sum_append] at this hsum hc hle ⊢
      omega

end JAM.Security

