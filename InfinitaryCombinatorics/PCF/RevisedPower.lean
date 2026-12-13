import InfinitaryCombinatorics.PCF.RevisedGCH

/-! The uniform version gives both the revised power and exact unions.
Neither the base nor the varying exponent needs to be regular. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y : Type u} {a : I → Cardinal.{u}} {J : Ideal I}
  {μ σ κ ρ L : Cardinal.{u}} {g : Section a}

noncomputable def revisedPower (L κ : Cardinal.{u}) : Cardinal.{u} :=
  covSize (Point L) κ κ κ

theorem revised_gch_exact (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ ≤ #X) :
    ∃ σ < μ, ℵ₀ < σ ∧ ∀ κ, σ ≤ κ → κ < μ → ExactBound X κ σ #X := by
  obtain ⟨σ,hσ,hs,h⟩ := uniform_covers hm hu X
  exact ⟨σ,hσ,hs,fun κ hk hk' => (h κ hk hk').trim hm hl hk'⟩

theorem revised_gch (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hl : μ ≤ L) :
    ∃ σ < μ, ℵ₀ < σ ∧ ∀ κ, σ ≤ κ → κ < μ → revisedPower L κ = L := by
  obtain ⟨σ,hσ,hs,h⟩ := uniform_covers hm hu (Point L)
  refine ⟨σ,hσ,hs,fun κ hk hk' => ?_⟩
  have h1 := (one_lt_aleph0.trans hs).trans_le hk
  have spec := covSize_spec (X := Point L) (κ := κ) le_rfl h1
  have hL : #(Point L) = L := mk_ord_toType _
  refine le_antisymm ((spec.2 ?_).trans_eq hL)
    (hL.symm.trans_le (CoverBound.base spec.1 (hs.le.trans hk)
      ((hk'.trans_le hl).trans_eq hL.symm) h1.le))
  obtain ⟨P,hP,hP',hc⟩ := h κ hk hk'
  refine ⟨P,hP,hP',fun S hS => ?_⟩
  obtain ⟨F,hF,hF',he⟩ := hc S hS
  exact ⟨F,hF,hF'.trans_le hk,he⟩

/-- Padding by one fixed κ-set gives the presentation with [X]^κ
on both sides. The witnesses here are covers, not exact unions. -/
theorem cover_iff_exact_size (hk : ℵ₀ ≤ κ) (hl : κ ≤ #X) :
    CoverBound X κ κ σ L ↔
    ∃ P : Set (Set X), #P ≤ L ∧ (∀ C ∈ P, #C = κ) ∧
      ∀ S : Set X, #S = κ → ∃ F : Set (Set X), F ⊆ P ∧ #F < σ ∧ S ⊆ ⋃₀ F := by
  obtain ⟨e⟩ := (show Nonempty (Point κ ↪ X) from (mk_ord_toType _).trans_le hl)
  let pad (S : Set X) := S ∪ range e
  have size (S : Set X) (h : #S ≤ κ) : #(pad S) = κ := by
    have he : #(range e) = κ := (mk_range_eq e e.injective).trans (mk_ord_toType _)
    exact le_antisymm ((mk_union_le _ _).trans ((add_le_add h he.le).trans_eq
      (add_eq_self hk))) (he.ge.trans (mk_le_mk_of_subset subset_union_right))
  constructor
  · rintro ⟨P,hp,hc,h⟩
    refine ⟨pad '' P,mk_image_le.trans hp,?_,fun S hS => ?_⟩
    · rintro _ ⟨C,hC,rfl⟩
      exact size _ (hc C hC)
    obtain ⟨F,hF,hf,he⟩ := h S hS.le
    refine ⟨pad '' F,image_mono hF,mk_image_le.trans_lt hf,fun x hx => ?_⟩
    obtain ⟨C,hC,hx'⟩ := mem_sUnion.mp (he hx)
    exact mem_sUnion.mpr ⟨pad C,mem_image_of_mem _ hC,Or.inl hx'⟩
  · rintro ⟨P,hp,hc,h⟩
    refine ⟨P,hp,fun C hC => (hc C hC).le,fun S hS => ?_⟩
    obtain ⟨F,hF,hf,he⟩ := h _ (size S hS)
    exact ⟨F,hF,hf,fun _ hx => he (Or.inl hx)⟩

/-- The same threshold bounds all the relevant complete pseudopowers. -/
theorem revised_gch_pp (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) :
    ∃ σ < μ, ℵ₀ < σ ∧ ∀ κ, σ ≤ κ → κ < μ →
      ∀ ν, κ < ν → ν ≤ L → ppGamma ν κ σ ≤ L := by
  obtain ⟨σ,hσ,hs,h⟩ := uniform_covers hm hu (Point L)
  have hL : #(Point L) = L := mk_ord_toType _
  refine ⟨σ,hσ,hs,fun κ hk hk' ν hv hv' => ?_⟩
  exact csSup_le' (s := {τ | GammaRep ν κ σ τ}) fun _ ht =>
    ((h κ hk hk').rep_le hv (hv'.trans_eq hL.symm) ht).trans_eq hL

end InfinitaryCombinatorics.PCF
