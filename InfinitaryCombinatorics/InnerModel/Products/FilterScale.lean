import InfinitaryCombinatorics.InnerModel.Products.Rows
import YesMetaZFC.SetTheory.Filter.Internal

/-! # Strict scales modulo an internal filter

A comparison is witnessed by an actual member of the filter. We use the
existing YesMetaZFC filter interface, including the common refinement
form of finite intersections. No completeness of the filter is needed.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ViaLt / viaLt_m (U f g) in M using I :=
  ⟪∃ Y ∈ U, ∀ i ∈ Y, ∀ x y, Formula.satisfies_orderedPairMem_iff(i,x,f) →
    Formula.satisfies_orderedPairMem_iff(i,y,g) → x ∈ y⟫

set_predicate Sees / sees_m (μ a U) in M using I :=
  ⟪∀ ξ ∈ μ, ∃ Y ∈ U, ∀ i ∈ Y, ∃ r, Formula.satisfies_orderedPairMem_iff(i,r,a) ∧ ξ ∈ r⟫

set_predicate Chain / chain_m (U F θ S) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(S,θ,F) ∧
    (∀ i j f g, i ∈ j → Formula.satisfies_orderedPairMem_iff(i,f,S) →
      Formula.satisfies_orderedPairMem_iff(j,g,S) → ViaLt(U,f,g)) ∧
    ∀ f ∈ F, ∃ j g, Formula.satisfies_orderedPairMem_iff(j,g,S) ∧ ViaLt(U,f,g)⟫

set_predicate ViaScale / viaScale_m (U F θ) in M using I :=
  ⟪∃ S, Chain(U,F,θ,S)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {μ X a F U f g h θ : M.Domain}

theoremₛ viaOfTail (sees : Sees I μ a U) (lt : TailLt I μ a f g) : ViaLt I U f g := by
  obtain_dep ⟨ξ, hm, high⟩ := lt
  obtain_dep ⟨Y, yu, large⟩ := sees ξ hm
  refine ⟨Y, yu, ?_⟩
  intro i iy x y ix iy'
  obtain_dep ⟨r, ir, xr⟩ := large i iy
  exact high i r x y ir xr ix iy'

theoremₛ transfer (sees : Sees I μ a U) (scale : Scale I μ a F θ) :
    ViaScale I U F θ := by
  obtain_dep ⟨S, fn, inc, top⟩ := scale
  refine ⟨S, fn, fun i j f g ij fi gj => viaOfTail C sees (inc i j f g ij fi gj), ?_⟩
  intro f fm
  obtain_dep ⟨i, g, ig, fg⟩ := top f fm
  exact ⟨i, g, ig, viaOfTail C sees fg⟩

theoremₛ viaTrans (ord : M.IsOrdinal μ) (fil : IsFilter_d X U)
    (mid : Section I μ X a g) (last : Section I μ X a h)
    (fg : ViaLt I U f g) (gh : ViaLt I U g h) : ViaLt I U f h := by
  obtain_dep ⟨B, bu, first⟩ := fg
  obtain_dep ⟨D, du, second⟩ := gh
  obtain_dep ⟨Y, yu, yb, yd⟩ := fil.2.2.2 B D bu du
  refine ⟨Y, yu, ?_⟩
  intro i iy x z ix iz
  obtain_dep ⟨y, _, iy'⟩ := mid.1.2.2 i (fil.1 Y yu i iy)
  exact (ord.mem (last.1.output_mem_of_pairMember iz)).transitive y
    (second i (yd i iy) y z iy' iz) x (first i (yb i iy) x y ix iy')

theoremₛ viaIrrefl (fil : IsFilter_d X U) (proper : Proper_d U)
    (row : Section I μ X a f) : ¬ ViaLt I U f f := by
  rintro ⟨Y, yu, below⟩
  obtain_dep ⟨i, iy⟩ := proper Y yu
  obtain_dep ⟨x, _, ix⟩ := row.1.2.2 i (fil.1 Y yu i iy)
  exact KP.mem_irrefl_d K x (below i iy x x ix ix)

end InfinitaryCombinatorics.DoddJensen.Products
