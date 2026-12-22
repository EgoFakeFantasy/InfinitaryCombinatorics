import Formalizations.UniversalNull.ChargeOrder

/-! A disjointness- and order-preserving map carrying a strictly
positive charge preserves binary disjoint sums, bottom and top. -/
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

include hw pg pf margin in
theoremₛ charged_zero (xx : ent X x L) (hx : M.mem x A) (hX : M.mem X B) :
    x = o ↔ X = z := by
  obtain ⟨_,_,gg⟩ := pg.1
  obtain ⟨_,_,fg⟩ := pf.1
  obtain ⟨r,_,rr⟩ := gg.2.2 _ hX
  obtain ⟨s,_,ss⟩ := fg.2.2 _ hx
  have eq := margin _ _ _ _ xx rr ss
  have hr := (pg.2.1 _ _ rr).1
  have hs := (pf.2.1 _ _ ss).1
  constructor
  · intro h
    apply charge_zero Z hw pg rr 1
    intro n
    have low := (value_le hr hs).mp eq.1 n
    have empty : digit hs n = 0 := Pricing.mesh_zero Z ((pf.2.1 _ _ ss).2.1 h _ _ (digit_entry hs n))
    rwa [empty,zero_add] at low
  intro h
  apply charge_zero Z hw pf ss 1
  intro n
  have low := (value_le hs hr).mp eq.2 n
  have empty : digit hr n = 0 := Pricing.mesh_zero Z ((pg.2.1 _ _ rr).2.1 h _ _ (digit_entry hr n))
  rwa [empty,zero_add] at low

include hw dst pg pf ff margin in
theoremₛ charged_top (xx : ent X x L) (top : ∀ Y, M.mem Y B → ent Y X S) :
    ∀ y, M.mem y A → ent y x R := by
  obtain ⟨u,sup⟩ := dst.sup A (fun _ h => h)
  obtain ⟨_,_,gg⟩ := pg.1
  obtain ⟨_,_,fg⟩ := pf.1
  obtain ⟨r,_,rr⟩ := gg.2.2 _ (ff.input_mem_of_pairMember xx)
  obtain ⟨s,_,ss⟩ := fg.2.2 _ (ff.output_mem_of_pairMember xx)
  obtain ⟨t,_,tt⟩ := fg.2.2 _ sup.1
  have hr := (pg.2.1 _ _ rr).1
  have ht := (pf.2.1 _ _ tt).1
  have tr : ValueLE_d M t r := by
    apply from_error ht hr (0 : Mesh Z hw)
    intro n
    have eq : digit hr n = n := Mesh.ext ((pg.2.1 _ _ rr).2.2.1 top _ _ (digit_entry hr n))
    rw [add_zero,eq]
    exact digit_le ht n
  have xu := charge_rigid Z hw dst pf ss tt (sup.2.1 _ (ff.output_mem_of_pairMember xx))
    (value_trans Z ht hr (pf.2.1 _ _ ss).1 tr (margin _ _ _ _ xx rr ss).1 hw)
  exact xu.symm ▸ sup.2.1

include hw bare dst pg pf ff mono apart margin in
theoremₛ charged_split_finite (xx : ent X x L) (yy : ent Y y L) (wu : ent W u L)
    (dis : BooleanZF.Meet_d pairs B S X Y z) (join : BooleanZF.Join_d pairs B S X Y W) :
    BooleanZF.Join_d pairs A R x y u := by
  have hx := ff.output_mem_of_pairMember xx
  have hy := ff.output_mem_of_pairMember yy
  have hu := ff.output_mem_of_pairMember wu
  obtain ⟨a,ja⟩ := binary_join Z dst hx hy
  obtain ⟨xw,yw⟩ := (join.2 W join.1).mp (bare.order.refl _ join.1)
  have au := (ja.2 _ hu).mpr ⟨mono _ _ _ _ xx wu xw,mono _ _ _ _ yy wu yw⟩
  obtain ⟨_,_,gg⟩ := pg.1
  obtain ⟨_,_,fg⟩ := pf.1
  obtain ⟨r,_,xr⟩ := gg.2.2 _ (ff.input_mem_of_pairMember xx)
  obtain ⟨s,_,ys⟩ := gg.2.2 _ (ff.input_mem_of_pairMember yy)
  obtain ⟨t,_,wt⟩ := gg.2.2 _ join.1
  obtain ⟨i,_,xi⟩ := fg.2.2 _ hx
  obtain ⟨j,_,yj⟩ := fg.2.2 _ hy
  obtain ⟨k,_,ak⟩ := fg.2.2 _ ja.1
  obtain ⟨l,_,ul⟩ := fg.2.2 _ hu
  have ht := (pg.2.1 _ _ wt).1
  have hk := (pf.2.1 _ _ ak).1
  have eq := sum_congr Z hw (pg.2.1 _ _ xr).1 (pg.2.1 _ _ ys).1 ht
    (pf.2.1 _ _ xi).1 (pf.2.1 _ _ yj).1 hk (pg.2.2 _ _ _ _ _ _ xr ys wt dis join)
    (pf.2.2 _ _ _ _ _ _ xi yj ak (apart _ _ _ _ xx yy dis) ja)
    (margin _ _ _ _ xx xr xi) (margin _ _ _ _ yy ys yj)
  have same := charge_rigid Z hw dst pf ak ul au (value_trans Z (pf.2.1 _ _ ul).1 ht hk
    (margin _ _ _ _ wu wt ul).2 eq.1 hw)
  exact same ▸ ja
include hw src dst pg pf ff mono apart margin in
theoremₛ charged_split (xx : ent X x L) (yy : ent Y y L) (wu : ent W u L)
    (dis : BooleanZF.Meet_d pairs B S X Y z) (join : BooleanZF.Join_d pairs B S X Y W) :
    BooleanZF.Join_d pairs A R x y u :=
  charged_split_finite Z hw src.toBoolean_d dst pg pf ff mono apart margin xx yy wu dis join

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
