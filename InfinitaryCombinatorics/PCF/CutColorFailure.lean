import InfinitaryCombinatorics.PCF.RowColorRanks

/-!
# Failure of a monochromatic return forces a hereditary second-step difference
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
theorem CutColorEdge.escape [Fintype L] (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hD : IsClub D) (c : Point δ → L)
    (hc : ¬∃ x : CutFiber P, x.site ∈ D ∧ x.law.Eventually (fun j => j ∈ D ∧ c j = c x.site))
    (hs : PcfProject.Stationary (clubSites P E))
    (he : ∀ T, PcfProject.Stationary T → ¬rowColors c (clubSites P T) ⊂ rowColors c (clubSites P E)) :
    ∃ T ⊆ clubSites P E, PcfProject.Stationary T ∧
      ∀ S ⊆ T, PcfProject.Stationary S →
        PcfProject.Stationary (clubSites P S \ clubSites P E) := by
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hl : #L < Order.cof (Point δ) :=
    (mk_lt_aleph0_iff.mpr inferInstance).trans (hu.trans_eq hco.symm)
  obtain ⟨l,T,hT,ht,hcT⟩ := exists_stationary_eqOn_const_of_small_codomain hcf
    (Cardinal.lift_lt.mpr hl) c (stationary_inter_isClub hcf hs hD)
  have hm : l ∈ rowColors c (clubSites P E) :=
    stationary_mono (fun _ hi => ⟨(hT hi).1,hcT hi⟩) ht
  refine ⟨T,(show T ⊆ clubSites P E ∩ D from hT).trans inter_subset_left,ht,?_⟩
  intro S hS hst
  by_contra hn
  apply he S hst
  refine ⟨rowColors.mod_club hd hu hn,fun hk => ?_⟩
  obtain ⟨i,⟨⟨U,hU,hU'⟩,hi⟩,hi'⟩ := hk hm D hD
  exact hc ⟨⟨(i,U),hU⟩,hi',U.eventually_mono hU' (fun j hj =>
    ⟨(hT (hS hj)).2,(show c j = l from hcT (hS hj)).trans hi.symm⟩)⟩

end InfinitaryCombinatorics.PCF
