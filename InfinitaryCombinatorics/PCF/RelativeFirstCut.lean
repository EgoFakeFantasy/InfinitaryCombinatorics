import InfinitaryCombinatorics.PCF.NestedCarrierCap

/-!
# The first support cut needs the lower bound only at the active coordinates
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {V₁ V₂ : Point δ → Ideal (Point δ)} {p q : Point δ → Cardinal.{u}}
  {H F : Set (Point δ)} {A : Point δ → Cardinal.{u}}
theorem OnSupport.relative_first_cut (ht : OnSupport A S τ)
    (h : CutRowData k μ G C)
    (hr : ∀ j, (A j).IsRegular) (hm : ∀ j ∈ S, k j ≤ A j) (hl : τ < μ)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) :
    (∃ i ∈ S, A i = τ) ∨ ∃ i ∈ StrictLimitPoints S, AtTail A S i τ := by
  classical
  let B (j) := if j ∈ S then A j else horizontalRow k 0 j
  have eq (j) (hj : j ∈ S) : B j = A j := if_pos hj
  have hr' (j) : (B j).IsRegular := by
    by_cases hs : j ∈ S
    · exact (eq j hs).symm ▸ hr j
    rw [show B j = horizontalRow k 0 j from if_neg hs]
    exact rowArray_regular h.aleph (j,0)
  have hm' (j) : k j ≤ B j := by
    by_cases hs : j ∈ S
    · rw [eq _ hs]
      exact hm j hs
    rw [show B j = horizontalRow k 0 j from if_neg hs]
    exact (base_lt_horizontalRow _ _ _).le
  have hb : OnSupport B S τ := by
    obtain ⟨V,hv,hs,hv'⟩ := ht
    exact ⟨V,hv,hs,tcf_of_eventual_eq hr hr' hv.1 (true_length_regular hr hv.1 hv')
      (V.eventually_mono ((hv.small_or_compl_small _).resolve_left hs)
        fun j hj => (eq j hj).symm) hv'⟩
  rcases hb.first_cut hl hr' hm' h.strict.monotone h.continuous he with
      ⟨i,hi,hv⟩|⟨i,hi,_,⟨U,hu,hs,hτ⟩,hmin⟩
  · exact .inl ⟨i,hi,(eq _ hi).symm.trans hv⟩
  have hE := (hu.small_or_compl_small _).resolve_left hs
  refine .inr ⟨i,hi,U,⟨hu,hE,?_⟩,tcf_of_eventual_eq hr' hr hu.1 (true_length_regular hr' hu.1 hτ)
    (U.eventually_mono hE fun _ hj => eq _ hj.1) hτ⟩
  intro j hj
  apply (hu.eventually_or_eventually_not (fun t => j < t)).resolve_right
  intro h'
  exact hmin j hj ⟨U,hu,fun hno => (hu.small_iff_not_eventually _).mp hno
    (U.eventually_mono (U.eventually_and hE h') fun _ h' => ⟨h'.1.1,le_of_not_gt h'.2⟩),hτ⟩

end InfinitaryCombinatorics.PCF
