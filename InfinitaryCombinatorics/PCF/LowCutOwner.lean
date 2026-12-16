import InfinitaryCombinatorics.PCF.SplitScale

/-!
# Disjoint final segments of a family of ladders
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}

/-- On each inner ladder the owner of a point is eventually the
correct outer address; the outer addresses themselves drop out. -/
theorem low_cut_owner (he : StrictMono e)
    (hd : ∀ m, ((Ideal.finiteSet ℕ).pushforward (x (e m))).Eventually fun l => l < e m)
    (hf : ∀ m, ∀ j < e m, ((Ideal.finiteSet ℕ).pushforward (x (e m))).Eventually fun l => j < l) :
    ∃ q : Point δ → Point δ, (∀ l, q l ∈ range e) ∧
      ∀ m, ((Ideal.finiteSet ℕ).pushforward (x (e m))).Eventually
        fun l => q l = e m ∧ l ∉ range e := by
  classical
  have h (l : Point δ) : ∃ t ∈ range e, ∀ m, l < e m → l < t ∧ t ≤ e m := by
    by_cases hx : (range e ∩ Ioi l).Nonempty
    · obtain ⟨t,ht,hl⟩ := wellFounded_lt.has_min _ hx
      exact ⟨t,ht.1,fun m hm => ⟨ht.2,le_of_not_gt (hl _ ⟨mem_range_self m,hm⟩)⟩⟩
    exact ⟨e 0,mem_range_self _,fun m hm => (hx ⟨e m,mem_range_self m,hm⟩).elim⟩
  choose q hq hp using h
  refine ⟨q,hq,fun m => ?_⟩
  let J := (Ideal.finiteSet ℕ).pushforward (x (e m))
  have ha : J.Eventually fun l => ∀ n < m, e n < l := by
    cases m with
    | zero => exact J.eventually_of_forall fun _ n hn => (Nat.not_lt_zero n hn).elim
    | succ m =>
      exact J.eventually_mono (hf _ _ (he (Nat.lt_succ_self m))) fun _ h n hn =>
        (he.monotone (Nat.le_of_lt_succ hn)).trans_lt h
  apply J.eventually_mono (J.eventually_and (hd m) ha)
  rintro l ⟨hl,ha⟩
  obtain ⟨u,hu⟩ := hq l
  obtain ⟨hx,hy⟩ := hp l m hl
  have hm : m ≤ u := le_of_not_gt fun hu' => hx.not_ge (hu.ge.trans (ha u hu').le)
  refine ⟨le_antisymm hy ((he.monotone hm).trans_eq hu),?_⟩
  rintro ⟨n,rfl⟩
  exact (ha n (he.lt_iff_lt.mp hl)).false

end InfinitaryCombinatorics.PCF
