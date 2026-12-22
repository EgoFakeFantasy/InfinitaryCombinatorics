import Formalizations.UniversalNull.ChargeSupremum

/-! No nonzero element can map to zero. Recover a marginal by
specializing a rectangle formula to a full event. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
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
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh Birth
open Samples.Disintegration
open YesMetaZFC.SetTheory.Internal

variable (hw : M.IsOmega w) (src : BooleanZF.Cba_d pairs B S z)
    (bare : BooleanZF.Boolean_d pairs B S z)
    (dst : BooleanZF.Cba_d pairs A R o)
    (pg : Probability_d pairs w B S z g) (pf : Probability_d pairs w A R o f)
    (ff : fn L B A)
    (mono : ∀ X Y x y, ent X x L → ent Y y L → ent X Y S → ent x y R)
    (apart : ∀ X Y x y, ent X x L → ent Y y L → BooleanZF.Meet_d pairs B S X Y z →
      BooleanZF.Meet_d pairs A R x y o)
    (margin : ∀ X x r s, ent X x L → ent X r g → ent x s f → ValueEq_d M r s)

include hw bare dst pg pf margin in
theoremₛ charged_injective_finite (hom : BooleanZF.Bh_d pairs B S z A R o L)
    (xx : ent X x L) (yx : ent Y x L) : X = Y := by
  have ff := hom.function
  have le {P Q} (px : ent P x L) (qx : ent Q x L) : ent P Q S := by
    have pb := ff.input_mem_of_pairMember px
    have qb := ff.input_mem_of_pairMember qx
    obtain ⟨N,neg⟩ := bare.imp _ _ qb bare.bot_mem
    obtain ⟨D,m⟩ := bare.meet _ _ pb neg.1
    obtain ⟨n,_,nn⟩ := ff.2.2 _ neg.1
    obtain ⟨d,da,dd⟩ := ff.2.2 _ m.1
    have h := hom.meet _ _ _ _ _ _ px nn dd m
    obtain ⟨dx,dn⟩ := BooleanZF.meet_bounds_d pairs dst.order h
    have dz := dst.toBoolean_d.disjoint_l pairs (ff.output_mem_of_pairMember qx) da
      (hom.neg _ _ _ _ qx nn neg) dx dn
    exact (bare.neg_test_l pairs pb qb neg m).mpr
      ((charged_zero Z hw pg pf margin dd da m.1).mp dz)
  exact bare.order.antisymm _ _ (ff.input_mem_of_pairMember xx)
    (ff.input_mem_of_pairMember yx) (le xx yx) (le yx xx)
include hw src dst pg pf margin in
theoremₛ charged_injective (hom : BooleanZF.Bh_d pairs B S z A R o L)
    (xx : ent X x L) (yx : ent Y x L) : X = Y :=
  charged_injective_finite Z hw src.toBoolean_d dst pg pf margin hom xx yx

include hw in
theoremₛ product_one (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s)
    (ht : UnitReal_d pairs w t) (one : ∀ n k, ent n k s → k = n)
    (prod' : ProductValue_d pairs w r s t) : ValueEq_d M r t := by
  obtain ⟨c,bound⟩ := (product_iff (Z := Z) hr hs ht hw).mp prod'
  apply from_near hr ht c
  intro n
  rcases n.nonneg.eq_or_lt with e|pos
  · have r0 := le_antisymm (le_trans (digit_le hr n) e.ge) (Mesh.nonneg _)
    have t0 := le_antisymm (le_trans (digit_le ht n) e.ge) (Mesh.nonneg _)
    rw [r0,t0]
    exact (Near.refl _).weaken c.nonneg
  have high : digit hs n = n := Mesh.ext (one _ _ (digit_entry hs n))
  have close := bound n
  rw [high] at close
  exact close.cancel pos

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
