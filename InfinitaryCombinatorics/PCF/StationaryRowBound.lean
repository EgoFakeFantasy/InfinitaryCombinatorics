import InfinitaryCombinatorics.PCF.TailLawSubstitution

/-!
# Reflection on a single club for countably many realized row heights
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
/-- On a single club, every retained label is accumulated at every
point. Only clubs are intersected; the stationary fibres are not. -/
theorem recurrent_height_club (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : PcfProject.Stationary S) (Z : ℕ → Set (Point δ)) :
    ∃ D : Set (Point δ), IsClub D ∧ D ⊆ StrictLimitPoints S ∧
      ∀ m, (Z m ∩ D).Nonempty → D ⊆ StrictLimitPoints (Z m) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  have hx (m) : ∃ A : Set (Point δ), IsClub A ∧
      ((Z m ∩ A).Nonempty → A ⊆ StrictLimitPoints (Z m)) := by
    by_cases hz : PcfProject.Stationary (Z m)
    · exact ⟨_,strictLimitPoints_isClub hcf (stationary_isCofinal hz),fun _ => Subset.rfl⟩
    obtain ⟨A,hA,havoid⟩ := (not_stationary_iff_exists_club_avoids _).mp hz
    exact ⟨A,hA,fun ⟨i,hi⟩ => (havoid i hi.2 hi.1).elim⟩
  choose F hF hf using hx
  refine ⟨StrictLimitPoints S ∩ ⋂ m, F m,(strictLimitPoints_isClub hcf
    (stationary_isCofinal hs)).inter hcf (IsClub.iInter hcf hω hF),inter_subset_left,?_⟩
  rintro m ⟨i,hi⟩ j hj
  exact hf m ⟨i,hi.1,mem_iInter.mp hi.2.2 m⟩ (mem_iInter.mp hj.2 m)

theorem SelfRowCap.propagate (h : SelfRowCap k μ G S d)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : i ∈ S) (hn : d < n)
    (hm : n ≤ m) (hsub : A ⊆ S) (ha : ∀ j ∈ A, TailRowLevel k S j n m) (hU : CutLaw A i U)
    (ht : HasTrueCofinality (frame (pairedRow k (fun _ => m)) U) (length τ)) :
    ∃ r ≥ m, τ = finStep (k i) (r+1) ∧ TailRowLevel k S i n r := by
  obtain ⟨W,hW,hv⟩ := hU.substitute_height hk hp ha ht
  obtain ⟨r,hmr,hr⟩ := h.law_height hk hp hg hc hi (hn.trans_le hm) (hU.enlarge hsub) ht
  exact ⟨r,hmr,hr,W,hW,hr ▸ hv⟩

end InfinitaryCombinatorics.PCF
