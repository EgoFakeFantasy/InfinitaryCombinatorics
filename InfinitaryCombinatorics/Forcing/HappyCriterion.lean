import InfinitaryCombinatorics.Forcing.HappyGeneric

/-!
# Mathias's criterion and the positive-reservoir MAD instance

Mathias, *Happy families*, Theorem 2.0, Corollary 2.5 and
Proposition 2.9. The first result in this file is their Boolean-name
counterpart in the ambient classical foundations. We do not construct
a transitive ground class or formalize the weak-choice metatheory.

For the MAD application no ultrafilter is assumed; indeed the generated
ideal of a MAD family is never an ultrafilter dual. Pure decision and
heredity do survive, unlike the proof by a common ultrafilter diagonal.
-/
namespace InfinitaryCombinatorics.Forcing.HappyMathias

open Set SetIdeal MADTheory

variable {J : SetIdeal ℕ} {D : Set (Condition J)}
variable {B : Type} [CompleteBooleanAlgebra B] {x : ℕ → B} {b : B}

/-- The same positive U-set gives a front after *any* finite stem
whose maximum lies in the set. No assumption about its other entries. -/
theorem ultra_front (hh : J.Happy) (hu : J.IsUltrafilterDual) (hd : DenseInOrder D) :
    ∃ y, J.Positive y ∧ ∀ s : Finset ℕ, ∀ hs : s.Nonempty,
      s.max' hs ∈ y → Front D s (after y s) := by
  have hm (t : Set ℕ) : J.Positive t ↔ t ∈ J.dual :=
    ⟨(hu.small_or_compl_small t.Mem).resolve_left,
      fun h he => hu.not_small_and_compl_small t.Mem ⟨he,h⟩⟩
  choose V _hV hp hf using fun s => dense_front hh hd s (show J.Positive univ from hh.1.1)
  have base : J.PositiveBase V := by
    intro T
    apply (hm _).mpr
    exact (Filter.biInter_mem T.finite_toSet).mpr fun i _ => (hm _).mp (hp i)
  obtain ⟨y,hy,diag⟩ := hh.2 V base
  exact ⟨y,hy,fun s hs m => (hf s).thin fun j hj =>
    diag.2 s hs m j hj.1 (hj.2 _ (s.max'_mem hs))⟩

/-- Theorem 2.0: infinitude and almost membership in every old
ultrafilter element are sufficient. Both may be local to b. -/
theorem of_pseudointersection (hh : J.Happy) (hu : J.IsUltrafilterDual)
    (hi : b ≤ infiniteValue x) (finite : ∀ a, J.Small (· ∈ a) → b ≤ finiteOn x a) :
    b ≤ genericValue J x := by
  classical
  refine le_genericValue.mpr fun D hd => ?_
  obtain ⟨y,hy,H⟩ := ultra_front hh hu hd
  apply refine_le
  intro c hc cb
  have l := cb.trans (finite (yᶜ) ((hu.small_or_compl_small y.Mem).resolve_left hy))
  have l' : c ⊓ finiteOn x (yᶜ) ≠ ⊥ := fun f => hc ((inf_eq_left.mpr l).symm.trans f)
  unfold finiteOn at l'
  obtain ⟨k,hk⟩ := positive_inf_join l'
  let d := c ⊓ (⨅ n ≥ k, ⨅ _ : n ∈ yᶜ, (x n)ᶜ)
  have no (n) (gn : k ≤ n) (out : n ∉ y) : d ≤ (x n)ᶜ :=
    inf_le_right.trans ((iInf_le _ n).trans ((iInf_le _ gn).trans (iInf_le _ out)))
  have dl : d ≤ infiniteValue x := inf_le_left.trans (cb.trans hi)
  have l'' : d ⊓ (⨆ m ≥ k, x m) ≠ ⊥ := by
    rw [inf_eq_left.mpr (dl.trans (iInf_le _ k))]
    exact hk
  obtain ⟨m,q⟩ := positive_inf_join l''
  obtain ⟨km,r⟩ := positive_inf_join q
  have ym : m ∈ y := by
    by_contra out
    exact r (bot_unique ((le_inf inf_le_right (inf_le_left.trans (no m km out))).trans
      inf_compl_eq_bot.le))
  obtain ⟨z,_,pat⟩ := finite_patterns r (inf_le_left.trans dl)
  obtain ⟨a,ha,ad,yes,off⟩ := pat m
  let s := (Finset.range (m+1)).filter (· ∈ z)
  have zm : m ∈ z := by
    by_contra out
    exact ha (bot_unique ((le_inf (ad.trans inf_le_right) (off m le_rfl out)).trans
      inf_compl_eq_bot.le))
  have ms : m ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self _),zm⟩
  have sm (i) (is : i ∈ s) : i ≤ m :=
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp is).1)
  have ne : s.Nonempty := ⟨m,ms⟩
  have em : s.max' ne = m := le_antisymm (sm _ (s.max'_mem ne)) (Finset.le_max' s _ ms)
  have l1 : a ≤ d := ad.trans inf_le_left
  refine ⟨a,ha,l1.trans inf_le_left,(H s ne (em.symm ▸ ym)).read
    (l1.trans dl) (le_inside.mpr ⟨?_,?_⟩)⟩
  · exact fun i h => yes i (sm i h) (Finset.mem_filter.mp h).2
  · intro i out miss
    rcases le_or_gt i m with low | high
    · exact off _ low fun zi => out (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le low),zi⟩)
    exact l1.trans (no i (km.trans high.le)
      (fun yi => miss ⟨yi,fun j hj => lt_of_le_of_lt (sm j hj) high⟩))

theorem generic_iff (hh : J.Happy) (hu : J.IsUltrafilterDual) :
    b ≤ genericValue J x ↔ b ≤ infiniteValue x ∧ ∀ a, J.Small (· ∈ a) → b ≤ finiteOn x a :=
  ⟨fun g => ⟨g.trans (generic_infinite hh.1),fun _ m => g.trans (generic_avoids hh.1 m)⟩,
    fun h => of_pseudointersection hh hu h.1 h.2⟩

/-- No change of forcing when passing to hereditary genericity.
In particular the statement concerns *all* ground members of A. -/
theorem positive_mad {A : Set (Set ℕ)} (ha : MAD A) :
    let J := generatedIdeal A
    let g := points J
    infiniteValue g = ⊤ ∧
    (∀ a ∈ A, finiteOn g a = ⊤) ∧
    (∀ x : ℕ → Completion (Condition J), infiniteValue x ⊓ subsetValue x g ≤ genericValue J x) ∧
    (∀ p : Condition J, ∀ z : Completion (Condition J),
      ∃ q ≤ p, q.val.stem = p.val.stem ∧ (cone q ≤ z ∨ cone q ≤ zᶜ)) := by
  have hh := generated_happy ha.1
  exact ⟨points_infinite hh.1,fun _ m => points_avoid hh.1 (inIdeal_of_mem m),
    points_hereditary hh,pure_decision hh⟩

end InfinitaryCombinatorics.Forcing.HappyMathias
