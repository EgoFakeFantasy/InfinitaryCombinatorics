import Formalizations.UniversalNull.GenericBoolean

/-! A definable map whose inverse images send generic filters to generic filters preserves every internal supremum. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Insertion
open Birth
variable {Φ Ψ Λ Θ Γ Δ Φ₀ Ψ₀ : M.Domain}
    (alg : BooleanZF.Cba_d pairs A R o) (pos : PositivePart_d M A R o C S)
    (big : BooleanZF.Cba_d pairs D V z) (part : PositivePart_d M D V z E T)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {α₀ β₀ : M.Domain → Prop} (ga : Generic_d M C S C α₀) (gb : Generic_d M E T E β₀)
    (ff : fn h A D)
    (pull : ∀ β₀, Generic_d M E T E β₀ → ∃ α₀, Generic_d M C S C α₀ ∧
       ∀ x y, ent x y h → (α₀ x ↔ β₀ y))

include big part onto in
theoremₛ eq_on_generics (hx : M.mem x D) (hy : M.mem y D)
    (eq : ∀ β₀, Generic_d M E T E β₀ → (β₀ x ↔ β₀ y)) : x = y :=
  big.order.antisymm _ _ hx hy
    (reflect_order Z big part enum onto hx hy (fun b g => (eq b g).mp))
    (reflect_order Z big part enum onto hy hx (fun b g => (eq b g).mpr))

include alg pos big part onto ff pull in
theoremₛ hom_by_filters : BooleanZF.Cbh_d pairs A R o D V z h := by
  refine ⟨⟨ff,?_,?_,?_⟩,?_⟩
  · obtain_dep ⟨v,hv,ov⟩ := ff.2.2 _ alg.bot_mem
    suffices v = z from this ▸ ov
    apply eq_on_generics Z big part enum onto hv big.bot_mem
    intro β₀ gb
    obtain ⟨α₀,ga,read⟩ := pull β₀ gb
    exact iff_of_false (fun b => (old_hit pos ga ((read _ _ ov).mpr b)).2 rfl)
      (fun b => (old_hit part gb b).2 rfl)
  · intro x y d a b c xa yb dc m
    have ha := ff.output_mem_of_pairMember xa
    have hb := ff.output_mem_of_pairMember yb
    obtain_dep ⟨l,ml⟩ := big.meet _ _ ha hb
    suffices c = l from this.symm ▸ ml
    apply eq_on_generics Z big part enum onto (ff.output_mem_of_pairMember dc) ml.1
    intro β₀ gb
    obtain ⟨α₀,ga,read⟩ := pull β₀ gb
    exact (read _ _ dc).symm.trans ((hit_meet Z alg pos ga (ff.input_mem_of_pairMember xa)
      (ff.input_mem_of_pairMember yb) m).trans ((and_congr (read _ _ xa) (read _ _ yb)).trans
        (hit_meet Z big part gb ha hb ml).symm))
  · intro x n y m xy nm neg
    have hy := ff.output_mem_of_pairMember xy
    obtain_dep ⟨l,nl⟩ := big.imp _ _ hy big.bot_mem
    suffices m = l from this.symm ▸ nl
    apply eq_on_generics Z big part enum onto (ff.output_mem_of_pairMember nm) nl.1
    intro β₀ gb
    obtain ⟨α₀,ga,read⟩ := pull β₀ gb
    exact (read _ _ nm).symm.trans ((hit_neg Z alg pos ga (ff.input_mem_of_pairMember xy) neg).trans
      ((not_congr (read _ _ xy)).trans (hit_neg Z big part gb hy nl).symm))
  intro I x y sub sup xy
  have hy := ff.output_mem_of_pairMember xy
  constructor
  · intro i j hi ij
    apply reflect_order Z big part enum onto (ff.output_mem_of_pairMember ij) hy
    intro β₀ gb gj
    obtain ⟨α₀,ga,read⟩ := pull β₀ gb
    exact (read _ _ xy).mp ((hit_join Z alg pos ga sub sup).mpr ⟨i,(read _ _ ij).mpr gj,hi⟩)
  intro d hd all
  apply reflect_order Z big part enum onto hy hd
  intro β₀ gb gy
  obtain ⟨α₀,ga,read⟩ := pull β₀ gb
  obtain_dep ⟨i,gi,hi⟩ := (hit_join Z alg pos ga sub sup).mp ((read _ _ xy).mpr gy)
  obtain_dep ⟨j,_,ij⟩ := ff.2.2 _ (sub _ hi)
  exact lift_hit Z big part gb ((read _ _ ij).mp gi) hd (all i j hi ij)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
