import JAM.Theorems.Security.Block
import JAM.Theorems.Security.Import

/-!
# Service isolation and no minting for a whole block (GP v0.8.1 §4, §12)

The facts about $\Delta_+$ (`Block.lean`) lifted to $\Upsilon$ (`JAM.importBlockWith`, for any
crypto `c`). After $\Delta_+$, accumulation stamps $a_a = \tau'$ on each accumulated service (§12, "Final
State Integration") and §12.4 integrates the preimages extrinsic; neither changes funds, creation slots or
parents. The services that act in some round are exactly those with a nonzero accumulation record
$(N, T, G)$ in the block's own statistics $\pi'_S$ (`Accumulated`, eq. 12.29 and §13.2).

* `block_isolation`: an account whose service and effective supervisor were not accumulated in the
  block is kept, with at most preimages provided; an id that had no account either still has none
  or holds an account created in this slot by an accumulated service.
* `block_no_mint`: the total funds after the block are at most those before.

Both have the named hypothesis `BlockRoom`, which is decidable from the prior and posterior state:
the accounts plus one per $\mathsf{M}_N$ of the gas the block's accumulation used (the sum of $G$ in
$\pi'_S$) fit in the public id range. `block_isolation` also has `hsc`: the account's recorded
`supervisorCreated` is not the block's slot, decidable from the prior state.
-/

namespace JAM.Security

open PVM

/-! ## Plumbing: what $\Upsilon$ and accumulation computed -/

/-- The accumulation statistics $\mathbf{S}$ (GP v0.8.1 eq. 12.29) of $\Delta_+$'s outcome
    $(n, \mathbf{t}, \mathbf{u})$ on reports $\mathbf{r}^*$, as `JAM.accumulate` computes them. -/
def accStats (r : List WorkReport) (n : Nat) (t : List DeferredTransfer) (u : List (Nat × Nat)) :
    List (Nat × AccStat) :=
  let accounted := r.take n
  let svcs := ((accounted.flatMap fun w => w.digests.map (·.service)) ++ t.map (·.dest) ++ u.map (·.1)).eraseDups.mergeSort
  svcs.filterMap fun s =>
    let N : Nat := (accounted.flatMap fun w => w.digests.filter (·.service == s)).length
    let T : Nat := (t.filter (·.dest == s)).length
    let G : Nat := ((u.filter (·.1 == s)).map (·.2)).sum
    if N = 0 ∧ T = 0 ∧ G = 0 then none else some (s, (N, T, G))

/-- The $a_a = \tau'$ stamp (GP v0.8.1 §12, "Final State Integration") on the services of `stats`, as `JAM.accumulate` does it. -/
def stampAcc (slot : Nat) (stats : List (Nat × AccStat)) (d : Accounts) : Accounts :=
  stats.foldl (fun (d : Accounts) (s, _) =>
    match d.get? s with
    | some a => d.insert s { a with lastAcc := slot }
    | none => d) d

theorem accumulate_ok {params : Params} {pre : AccState} {slot : Nat} {reports : List WorkReport}
    {acc : AccResult} (h : accumulate params pre slot reports = .ok acc) :
    ∃ (rStar : List WorkReport) (fuel : Nat) (g : Int) (n : Nat) (e' : PartialState)
      (b : List (Nat × List UInt8)) (u : List (Nat × Nat)) (t : List DeferredTransfer),
      accSeq params pre.entropy slot fuel g [] rStar pre.pstate pre.pstate.alwaysAcc =
        .ok (n, e', b, u, t) ∧
      acc.stats = accStats rStar n t u ∧
      acc.state.pstate.accounts = stampAcc slot (accStats rStar n t u) e'.accounts := by
  unfold accumulate at h
  dsimp only at h
  obtain ⟨⟨n, e', b, u, t⟩, hs, h⟩ := bind_ok h
  cases h
  exact ⟨_, _, _, n, e', b, u, t, hs, rfl, rfl⟩

theorem preimages_ok {prior post : Accounts} {xs : List (Nat × List UInt8)} {slot : Nat}
    {d : Accounts} (h : preimages prior post xs slot = .ok d) :
    d = integrateProvisions slot post (Std.ExtTreeSet.ofList xs) := by
  unfold preimages at h
  repeat' split at h
  all_goals first | exact (Except.ok.inj h).symm | cases h

/-- What an accepted block's accumulation and preimage integration computed. -/
theorem importBlockWith_acc {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {tr : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', tr)) :
    ∃ (pre : AccState) (avail : List WorkReport) (acc : AccResult)
      (incoming : List WorkReport) (xp : List (Nat × List UInt8)),
      pre.pstate = σ.partialState ∧
      accumulate params pre B.header.slot avail = .ok acc ∧
      σ'.accounts = integrateProvisions B.header.slot acc.state.pstate.accounts
        (Std.ExtTreeSet.ofList xp) ∧
      σ'.serviceStats = serviceStats incoming xp acc.stats := by
  unfold importBlockWith at h
  dsimp only at h
  split at h
  case' h_1 => obtain ⟨_, -, h⟩ := bind_ok h
  all_goals
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨dOut, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨⟨saf', sOut⟩, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨_, -, h⟩ := bind_ok h
    obtain ⟨⟨avail, rhoDD⟩, -, h⟩ := bind_ok h
    obtain ⟨gOut, -, h⟩ := bind_ok h
    obtain ⟨acc, hacc, h⟩ := bind_ok h
    obtain ⟨accounts', hpre, h⟩ := bind_ok h
    cases h
    exact ⟨_, avail, acc, _, _, rfl, mapError_ok hacc, preimages_ok (mapError_ok hpre), rfl⟩

/-! ## The block's accumulation statistics -/

theorem lookup_mem_keys {l : List (Nat × AccStat)} {s : Nat} {v : AccStat} (h : l.lookup s = some v) :
    s ∈ l.map (·.1) := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    obtain ⟨k, w⟩ := x
    unfold List.lookup at h
    split at h
    · rename_i hx; simp only [beq_iff_eq] at hx; simp [hx]
    · exact List.mem_cons_of_mem _ (ih h)

theorem lookup_stats (xs : List Nat) (A B C : Nat → Nat) (s : Nat)
    (hs : s ∉ xs → A s = 0 ∧ B s = 0 ∧ C s = 0) :
    ((xs.filterMap fun s => if A s = 0 ∧ B s = 0 ∧ C s = 0 then none else some (s, (A s, B s, C s))).lookup
      s).getD (0, 0, 0) = (A s, B s, C s) := by
  induction xs with
  | nil => obtain ⟨h1, h2, h3⟩ := hs (by simp); simp [h1, h2, h3]
  | cons x xs ih =>
    rw [List.filterMap_cons]
    by_cases hx : A x = 0 ∧ B x = 0 ∧ C x = 0
    · rw [ite_eq_left hx]
      by_cases hsx : s = x
      · subst hsx; exact ih (fun _ => hx)
      · exact ih (fun h => hs (by simp [hsx, h]))
    · rw [ite_eq_right hx]
      simp only [List.lookup_cons]
      by_cases hsx : s = x
      · subst hsx; simp
      · have : (s == x) = false := by simp [hsx]
        rw [this]
        exact ih (fun h => hs (by simp [hsx, h]))

/-- The accumulation record of `s` in $\mathbf{S}$: $(N(s), T(s), G(s))$ of eq. 12.29, zero for a
    service outside $\mathbf{S}$. -/
theorem accStats_lookup (r : List WorkReport) (n : Nat) (t : List DeferredTransfer)
    (u : List (Nat × Nat)) (s : Nat) :
    ((accStats r n t u).lookup s).getD (0, 0, 0) =
      (((r.take n).flatMap fun w => w.digests.filter (·.service == s)).length,
        (t.filter (·.dest == s)).length, ((u.filter (·.1 == s)).map (·.2)).sum) := by
  unfold accStats
  dsimp only
  apply lookup_stats
  intro hs
  rw [List.mem_mergeSort, List.mem_eraseDups] at hs
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, not_or, not_exists, not_and] at hs
  obtain ⟨⟨h1, h2⟩, h3⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    intro d hd
    simp only [List.mem_flatMap, List.mem_filter, beq_iff_eq] at hd
    obtain ⟨w, hw, hd, rfl⟩ := hd
    exact h1 w hw d hd rfl
  · rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    intro x hx
    simp only [List.mem_filter, beq_iff_eq] at hx
    exact h2 x hx.1 hx.2
  · have : u.filter (·.1 == s) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro p hp
      simp only [List.mem_filter, beq_iff_eq] at hp
      exact h3 p hp.1 hp.2
    rw [this]; rfl

theorem getElem?_ofList_map {β : Type} {active : List Nat} (hnd : active.Nodup) {R : Nat → β} {s : Nat}
    (hm : s ∈ active) : (Std.ExtTreeMap.ofList (active.map fun s => (s, R s)) compare)[s]? = some (R s) := by
  refine Std.ExtTreeMap.getElem?_ofList_of_mem (k := s) Std.ReflCmp.compare_self ?_
    (List.mem_map.2 ⟨s, hm, rfl⟩)
  rw [List.pairwise_map]
  refine hnd.imp ?_
  intro a b hab
  exact fun hc => hab (Nat.compare_eq_eq.1 hc)

/-- The accumulation record of `s` in $\pi'_S$ is its record in $\mathbf{S}$ (GP v0.8.1 §13.2). -/
theorem serviceStats_acc (incoming : List WorkReport) (xp : List (Nat × List UInt8))
    (acc : List (Nat × AccStat)) (s : Nat) :
    (((serviceStats incoming xp acc).get? s).map (·.accumulation)).getD (0, 0, 0) =
      (acc.lookup s).getD (0, 0, 0) := by
  unfold serviceStats
  dsimp only
  generalize hact : ((incoming.flatMap (·.digests)).map (·.service) ++ xp.map (·.1) ++
    acc.map (·.1)).eraseDups = active
  have hnd : active.Nodup := hact ▸ nodup_eraseDups _
  by_cases hm : s ∈ active
  · rw [Std.ExtTreeMap.get?_eq_getElem?, getElem?_ofList_map hnd hm]
    rfl
  · rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_ofList_of_contains_eq_false]
    · have : acc.lookup s = none := by
        cases hl : acc.lookup s with
        | none => rfl
        | some v =>
          exfalso; apply hm
          rw [← hact, List.mem_eraseDups]
          exact List.mem_append_right _ (lookup_mem_keys hl)
      rw [this]; rfl
    · simp only [List.map_map, List.contains_eq_any_beq, List.any_eq_false, beq_iff_eq]
      intro x hx
      simp only [List.mem_map, Function.comp] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      intro hys; subst hys; exact hm hy

/-! ## Accumulated services and the gas the block used -/

/-- The accumulation record $(N, T, G)$ of service `s` in the statistics $\pi'_S$ of the posterior
    state (GP v0.8.1 §13.2), zero for a service without a record. -/
def accStat (σ' : State) (s : Nat) : AccStat :=
  ((σ'.serviceStats.get? s).map (·.accumulation)).getD (0, 0, 0)

/-- Service `s` was accumulated in the block that produced `σ'`: its accumulation record in
    $\pi'_S$ is nonzero (it had a work digest accumulated, received a deferred transfer, or used
    gas; GP v0.8.1 eq. 12.29). -/
def Accumulated (σ' : State) (s : Nat) : Prop := accStat σ' s ≠ (0, 0, 0)

/-- The gas the block's accumulation used: the sum of $G$ over $\pi'_S$. -/
def accGasUsed (σ' : State) : Nat := (σ'.serviceStats.keys.map fun s => (accStat σ' s).2.2).sum

/-- **Named hypothesis `BlockRoom`.** The prior accounts plus one per $\mathsf{M}_N$ of the gas the
    block's accumulation used (`accGasUsed`, from the block's own statistics) fit in the public id
    range (`IdRoom`). Decidable from $\sigma$ and $\sigma'$. -/
def BlockRoom (σ σ' : State) : Prop := IdRoom σ.accounts.size (accGasUsed σ')

theorem sum_single_beq (K : List Nat) (hK : K.Nodup) (k c : Nat) :
    (K.map fun s => if k == s then c else 0).sum = if k ∈ K then c else 0 := by
  induction K with
  | nil => simp
  | cons x K ih =>
    obtain ⟨hx, hK⟩ := List.nodup_cons.1 hK
    simp only [List.map_cons, List.sum_cons, ih hK, List.mem_cons]
    by_cases h : k = x
    · subst h; simp [hx]
    · have : (k == x) = false := by simp [h]
      simp [this, h]

theorem sum_filter_keys (u : List (Nat × Nat)) (K : List Nat) (hK : K.Nodup)
    (hu : ∀ p ∈ u, p.2 ≠ 0 → p.1 ∈ K) :
    (K.map fun s => ((u.filter (·.1 == s)).map (·.2)).sum).sum = (u.map (·.2)).sum := by
  induction u with
  | nil => simp only [List.filter_nil, List.map_nil, List.sum_nil]; clear hu hK; induction K <;> simp_all
  | cons p u ih =>
    have : ∀ s, ((((p :: u).filter (·.1 == s)).map (·.2)).sum) =
        (if p.1 == s then p.2 else 0) + ((u.filter (·.1 == s)).map (·.2)).sum := by
      intro s; rw [List.filter_cons]; split <;> simp_all
    simp only [this]
    rw [sum_map_add', sum_single_beq K hK, ih (fun q hq => hu q (List.mem_cons_of_mem _ hq))]
    simp only [List.map_cons, List.sum_cons]
    split
    · rfl
    · rename_i h
      have : p.2 = 0 := Classical.byContradiction fun h2 => h (hu p List.mem_cons_self h2)
      omega

/-! ## The $a_a = \tau'$ stamp -/

theorem stampAcc_get (slot : Nat) (l : List (Nat × AccStat)) (d : Accounts) (k : Nat) :
    (stampAcc slot l d).get? k =
      if k ∈ l.map (·.1) then (d.get? k).map (fun a => { a with lastAcc := slot }) else d.get? k := by
  induction l generalizing d with
  | nil => simp [stampAcc]
  | cons x l ih =>
    obtain ⟨s, v⟩ := x
    have hstep : (match d.get? s with
        | some a => d.insert s { a with lastAcc := slot }
        | none => d).get? k =
        if k = s then (d.get? k).map (fun a => { a with lastAcc := slot }) else d.get? k := by
      split
      · rename_i a ha
        rw [get?_insert]
        by_cases hks : k = s
        · subst hks; simp only [↓reduceIte, ha, Option.map_some]
        · simp only [hks, Ne.symm hks, ↓reduceIte]
      · rename_i ha
        by_cases hks : k = s
        · subst hks; simp only [↓reduceIte, ha, Option.map_none]
        · simp only [hks, ↓reduceIte]
    unfold stampAcc at ih ⊢
    rw [List.foldl_cons, ih, hstep]
    simp only [List.map_cons, List.mem_cons]
    by_cases hks : k = s
    · subst hks; cases d.get? k <;> simp
    · simp only [hks, ↓reduceIte, false_or]

theorem stampAcc_total (slot : Nat) (l : List (Nat × AccStat)) (d : Accounts) :
    totalBalance (stampAcc slot l d) = totalBalance d := by
  induction l generalizing d with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨s, v⟩ := x
    unfold stampAcc at ih ⊢
    rw [List.foldl_cons, ih]
    dsimp only
    split
    · rename_i a ha; exact totalBalance_insert_funds ha rfl
    · rfl

theorem mem_accStats_keys {r : List WorkReport} {n : Nat} {t : List DeferredTransfer}
    {u : List (Nat × Nat)} {k : Nat} (h : k ∈ (accStats r n t u).map (·.1)) :
    ¬ (((r.take n).flatMap fun w => w.digests.filter (·.service == k)).length = 0 ∧
      (t.filter (·.dest == k)).length = 0 ∧ ((u.filter (·.1 == k)).map (·.2)).sum = 0) := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  unfold accStats at hp
  obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 hp
  dsimp only at hx
  split at hx
  · cases hx
  · rename_i hz; cases hx; exact hz

/-! ## The block-level theorems -/

/-- What an accepted block's accumulation computed, with the posterior statistics read off. -/
theorem importBlockWith_accSeq {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State}
    {B : Block} {tr : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', tr)) :
    ∃ (entropy : List UInt8) (rStar : List WorkReport) (fuel : Nat) (g : Int) (n : Nat)
      (e' : PartialState) (b : List (Nat × List UInt8)) (u : List (Nat × Nat))
      (t : List DeferredTransfer),
      accSeq params entropy B.header.slot fuel g [] rStar σ.partialState σ.alwaysAcc =
        .ok (n, e', b, u, t) ∧
      (∃ p : Provisions, σ'.accounts = integrateProvisions B.header.slot
        (stampAcc B.header.slot (accStats rStar n t u) e'.accounts) p) ∧
      ∀ s, accStat σ' s =
        (((rStar.take n).flatMap fun w => w.digests.filter (·.service == s)).length,
          (t.filter (·.dest == s)).length, ((u.filter (·.1 == s)).map (·.2)).sum) := by
  obtain ⟨pre, avail, acc, inc, xp, hpre, ha, hacc, hss⟩ := importBlockWith_acc h
  obtain ⟨rStar, fuel, g, n, e', b, u, t, hs, hst, hacc2⟩ := accumulate_ok ha
  refine ⟨pre.entropy, rStar, fuel, g, n, e', b, u, t, ?_, ⟨_, by rw [hacc, hacc2]⟩, ?_⟩
  · rw [hpre] at hs; exact hs
  · intro s; unfold accStat; rw [hss, serviceStats_acc, hst, accStats_lookup]

theorem accumulated_of_active {σ' : State} {r : List WorkReport} {n : Nat}
    {t : List DeferredTransfer} {u : List (Nat × Nat)}
    (hst : ∀ s, accStat σ' s =
        (((r.take n).flatMap fun w => w.digests.filter (·.service == s)).length,
          (t.filter (·.dest == s)).length, ((u.filter (·.1 == s)).map (·.2)).sum))
    {s : Nat} (h : BlockActive r n t u s) : Accumulated σ' s := by
  unfold Accumulated
  rw [hst]
  intro h0
  simp only [Prod.mk.injEq] at h0
  obtain ⟨h1, h2, h3⟩ := h0
  rcases h with ⟨w, hw, d, hd, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨p, hp, rfl, hp2⟩
  · rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem] at h1
    exact h1 d (List.mem_flatMap.2 ⟨w, hw, List.mem_filter.2 ⟨hd, by simp⟩⟩)
  · rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem] at h2
    exact h2 x (List.mem_filter.2 ⟨hx, by simp⟩)
  · have := le_sum_of_mem' (List.mem_map_of_mem (f := (·.2)) (List.mem_filter.2 ⟨hp, by simp⟩ :
      p ∈ u.filter (·.1 == p.1)))
    omega

theorem used_le_accGasUsed {σ' : State} {r : List WorkReport} {n : Nat}
    {t : List DeferredTransfer} {u : List (Nat × Nat)}
    (hst : ∀ s, accStat σ' s =
        (((r.take n).flatMap fun w => w.digests.filter (·.service == s)).length,
          (t.filter (·.dest == s)).length, ((u.filter (·.1 == s)).map (·.2)).sum)) :
    (u.map (·.2)).sum ≤ accGasUsed σ' := by
  unfold accGasUsed
  rw [← sum_filter_keys u σ'.serviceStats.keys Std.ExtTreeMap.nodup_keys]
  · simp only [hst]; exact Nat.le_refl _
  · intro p hp hp2
    have hA : Accumulated σ' p.1 := accumulated_of_active hst (.inr (.inr ⟨p, hp, rfl, Nat.pos_of_ne_zero hp2⟩))
    rw [Std.ExtTreeMap.mem_keys]
    unfold Accumulated accStat at hA
    cases hg : σ'.serviceStats.get? p.1 with
    | none => rw [hg] at hA; exact absurd rfl hA
    | some v =>
      rw [Std.ExtTreeMap.get?_eq_getElem?] at hg
      exact Std.ExtTreeMap.mem_iff_isSome_getElem?.2 (by rw [hg]; rfl)

/-- **Service isolation over a block** (GP v0.8.1 §4, §12). If $\Upsilon$ accepts block `B` on
    $\sigma$ with posterior $\sigma'$, and service `k` and its effective supervisor
    $E_\delta(k)$ were not accumulated in the block (`Accumulated`, from $\pi'_S$), then `k`'s
    account is unchanged, or is its prior account with at most preimages provided in this slot
    (§12.4 and $I$ of eq. `accpar`); and if `k` had no account, it still has none or holds an
    account created in this slot whose parent was accumulated.

    Named hypotheses:
    * `hroom : BlockRoom σ σ'`: the prior accounts plus one per $\mathsf{M}_N$ of the gas the
      block's accumulation used (the sum of $G$ in $\pi'_S$) fit in the public id range.
      Decidable from $\sigma$ and $\sigma'$.
    * `hsc`: `k`'s recorded `supervisorCreated` is not the block's slot $\tau' = \mathbf{H}_T$.
      Decidable from $\sigma$. It holds in every state that $\Upsilon$ reaches from a genesis
      state whose creation slots are at most its $\tau$ (argued, not proved here): the field is
      only ever set to the creation slot of an existing account (by `new` and by the host call
      that sets a supervisor, B.7), which is at most the slot of the block that sets it, and each block's slot exceeds
      its parent's. -/
theorem block_isolation {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State} {B : Block}
    {tr : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', tr))
    (hroom : BlockRoom σ σ') (k : Nat) (hk : ¬ Accumulated σ' k)
    (hku : ¬ Accumulated σ' (effectiveSupervisor σ.accounts k))
    (hsc : ∀ a, σ.accounts.get? k = some a → a.supervisorCreated ≠ B.header.slot) :
    σ'.accounts.get? k = σ.accounts.get? k ∨
      (∃ a a', σ.accounts.get? k = some a ∧ σ'.accounts.get? k = some a' ∧
        Provided B.header.slot a a') ∨
      (σ.accounts.get? k = none ∧ ∃ s, Accumulated σ' s ∧ ∃ a, σ'.accounts.get? k = some a ∧
        a.created = B.header.slot ∧ a.parent = s) := by
  obtain ⟨entropy, rStar, fuel, g, n, e', b, u, t, hs, ⟨P, hacc⟩, hst⟩ := importBlockWith_accSeq h
  have hroom' : IdRoom σ.partialState.accounts.size ((u.map (·.2)).sum) :=
    IdRoom.mono hroom (used_le_accGasUsed hst)
  have hkey : k ∉ (accStats rStar n t u).map (·.1) := fun hm =>
    hk (by unfold Accumulated; rw [hst]; intro h0; simp only [Prod.mk.injEq] at h0; exact mem_accStats_keys hm h0)
  have hstamp : (stampAcc B.header.slot (accStats rStar n t u) e'.accounts).get? k = e'.accounts.get? k := by
    rw [stampAcc_get, ite_eq_right hkey]
  have hpf := (integrateProvisions_from B.header.slot
    (stampAcc B.header.slot (accStats rStar n t u) e'.accounts) P).1 k
  rw [← hacc, hstamp] at hpf
  cases ha : σ.accounts.get? k with
  | some a =>
    obtain ⟨a', ha', hp⟩ := accSeq_isolation fuel g [] rStar σ.partialState σ.alwaysAcc n e' b u t hs
      hroom' k a ha (hsc a ha) (fun hb => hk (accumulated_of_active hst hb))
      (fun hb => hku (accumulated_of_active hst hb))
    right; left
    rcases hpf with hpf | ⟨a1, a2, h1, h2, hp2⟩
    · exact ⟨a, a', rfl, hpf.trans ha', hp⟩
    · rw [ha'] at h1; cases h1
      exact ⟨a, a2, rfl, h2, hp.trans hp2⟩
  | none =>
    cases he : e'.accounts.get? k with
    | none =>
      left
      rcases hpf with hpf | ⟨a1, a2, h1, -, -⟩
      · rw [hpf, he]
      · rw [he] at h1; cases h1
    | some a' =>
      rcases accSeq_origin fuel g [] rStar σ.partialState σ.alwaysAcc n e' b u t hs hroom' k a' he with
        ⟨a0, h0, -⟩ | ⟨hc, s, hsa, hpar⟩
      · exact absurd (h0.symm.trans ha) (by simp)
      right; right
      refine ⟨rfl, s, accumulated_of_active hst hsa, ?_⟩
      rcases hpf with hpf | ⟨a1, a2, h1, h2, hp2⟩
      · exact ⟨a', hpf.trans he, hc, hpar⟩
      · rw [he] at h1; cases h1
        exact ⟨a2, h2, hp2.created.1.trans hc, hp2.created.2.trans hpar⟩

/-- **No minting over a block** (GP v0.8.1 §4, §12). If $\Upsilon$ accepts block `B` on $\sigma$
    with posterior $\sigma'$, the total funds (balances plus supervisor balances) of $\delta'$ are at
    most those of $\delta$. The inequality can be strict, by the paper's definitions: a deferred
    transfer whose receiver has no account when it is accumulated (ejected earlier in the block) is
    lost (eq. B.9, first case), and so are deferred transfers still pending when $\Delta_+$ stops
    (eq. `accseq`, the case $n = 0$).

    Named hypothesis `hroom : BlockRoom σ σ'`: the prior accounts plus one per $\mathsf{M}_N$ of the
    gas the block's accumulation used fit in the public id range. Decidable from $\sigma$ and
    $\sigma'$. -/
theorem block_no_mint {params : Params} {c : Crypto} {chain : Chain} {σ σ' : State} {B : Block}
    {tr : ImportTrace} (h : importBlockWith params c chain σ B = .ok (σ', tr))
    (hroom : BlockRoom σ σ') : totalBalance σ'.accounts ≤ totalBalance σ.accounts := by
  obtain ⟨entropy, rStar, fuel, g, n, e', b, u, t, hs, ⟨P, hacc⟩, hst⟩ := importBlockWith_accSeq h
  have hroom' : IdRoom σ.partialState.accounts.size ((u.map (·.2)).sum) :=
    IdRoom.mono hroom (used_le_accGasUsed hst)
  have := accSeq_no_mint fuel g [] rStar σ.partialState σ.alwaysAcc n e' b u t hs hroom'
  rw [hacc, (integrateProvisions_from _ _ _).2, stampAcc_total]
  simp only [xferSum, List.map_nil, List.sum_nil, Nat.add_zero] at this
  exact this

end JAM.Security
