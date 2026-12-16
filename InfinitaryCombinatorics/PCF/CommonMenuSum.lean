import InfinitaryCombinatorics.PCF.UniformColumnExchange

/-!
# Lift a single prescribed outer reading through actual localized witnesses, keeping the same prefix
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
theorem CutRowData.menu_sum (h : CutRowData k μ G C) (u : U.IsUltrafilterDual)
    (hA : ∀ j, OnSupport (rowArray k) (columnMenu S a) (A j))
    (ht : HasTrueCofinality (frame A U) (length τ))
    (hv : U.Eventually (fun j => A j < k i)) :
    OnSupport (rowArray k) (columnMenu (S ∩ Iio i) a) τ := by
  classical
  have hr := rowArray_regular h.aleph
  have hy (j) : ∃ V : Ideal (Point δ × ℕ), V.IsUltrafilterDual ∧
      V.Eventually (columnMenu S a ∩ {x | rowArray k x ≤ A j} : Set (Point δ × ℕ)) ∧
      HasTrueCofinality (frame (rowArray k) V) (length (A j)) := by
    obtain ⟨V,hV,hs,ht'⟩ := (hA j).truncate hr
    exact ⟨V,hV,(hV.small_or_compl_small _).resolve_left hs,ht'⟩
  choose V hV he hT using hy
  have hp (x) : #(Point δ) < rowArray k x :=
    (h.size x.1).trans (base_lt_horizontalRow k x.2 x.1)
  refine ⟨U.fubini V,u.fubini V hV,?_,fubini_tcf hr hp V hV hT u ht⟩
  intro hn
  apply ((u.fubini V hV).small_iff_not_eventually _).mp hn
  apply (Ideal.fubini_eventually_iff _ _ _).mpr
  apply U.eventually_mono hv
  intro j hj
  apply (V j).eventually_mono (he j)
  intro x hx
  have he' := (base_lt_horizontalRow k x.2 x.1).trans_le (show rowArray k x ≤ A j from hx.2)
  exact ⟨⟨hx.1.1,h.strict.lt_iff_lt.mp (he'.trans hj)⟩,hx.1.2⟩

theorem CutRowData.block_carrier (h : CutRowData k μ G C)
    (ht : τ.IsRegular) (hl : k i < τ) (hu : τ ≤ horizontalRow k 0 i) :
    τ ∈ range (rowArray k) := by
  rcases hu.eq_or_lt with he|hu'
  · exact ⟨(i,0),he.symm⟩
  have hb : τ < omegaStep (k i) := lt_of_le_of_ne (Order.lt_succ_iff.mp hu')
    (fun he => (omegaStep_singular (h.aleph i)).not_isRegular (he ▸ ht))
  obtain ⟨m,hm⟩ := below_omegaStep hb
  obtain ⟨s,hs⟩ := mem_finStep_interval hl hm.le
  exact ⟨(i,s.val+1),hs.symm⟩

end InfinitaryCombinatorics.PCF
