import Formalizations.UniversalNull.VoterPrice
import Formalizations.UniversalNull.FiniteAntichain

/-! Strict positivity and order, at arbitrary internal precision. -/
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
open YesMetaZFC.SetTheory.Internal

variable (hw : M.IsOmega w) (src : BooleanZF.Cba_d pairs B S z)
    (dst : BooleanZF.Cba_d pairs A R o)
    (pg : Probability_d pairs w B S z g) (pf : Probability_d pairs w A R o f)
    (ff : fn L B A)
    (mono : ∀ X Y x y, ent X x L → ent Y y L → ent X Y S → ent x y R)
    (apart : ∀ X Y x y, ent X x L → ent Y y L → BooleanZF.Meet_d pairs B S X Y z →
      BooleanZF.Meet_d pairs A R x y o)
    (margin : ∀ X x r s, ent X x L → ent X r g → ent x s f → ValueEq_d M r s)

include hw pf in
theoremₛ charge_zero (xr : ent x r f) (c : Mesh Z hw)
    (bound : ∀ n, digit (pf.2.1 _ _ xr).1 n ≤ c) : x = o := by
  have hr := (pf.2.1 _ _ xr).1
  by_contra nz
  obtain ⟨p,k,pk,inh⟩ := (pf.2.1 _ _ xr).2.2.2 nz
  let n : Mesh Z hw := ⟨p,hr.1.input_mem_of_pairMember pk⟩
  have pos : 0 < digit hr n :=
    (pos_iff _).mpr (by rw [digit_at hr (n := n) pk]; exact inh)
  apply pos.not_ge
  apply remove_error ((c+1)*n)
  intro m
  rw [zero_mul,zero_add]
  exact le_trans (coherent hr n m) (mul_le_mul_of_nonneg_right
    (add_le_add_left (bound m) 1) n.nonneg)

include hw dst pf in
theoremₛ charge_le (xr : ent x r f) (ys : ent y s f) (xy : ent x y R) :
    ValueLE_d M r s := by
  obtain ⟨_,_,fg⟩ := pf.1
  obtain ⟨d,hd,dis,add⟩ := remainder Z hw dst (fg.input_mem_of_pairMember ys)
    (fg.input_mem_of_pairMember xr) xy
  obtain ⟨t,_,dt⟩ := fg.2.2 _ hd
  have hr := (pf.2.1 _ _ xr).1
  have hs := (pf.2.1 _ _ ys).1
  have ht := (pf.2.1 _ _ dt).1
  apply from_error hr hs (1+1 : Mesh Z hw)
  intro n
  have near := sum_error hr ht hs (pf.2.2 _ _ _ _ _ _ xr dt ys dis add) n
  exact le_trans (le_add_of_nonneg_right (Mesh.nonneg _)) near.1

include hw dst pf in
theoremₛ charge_rigid (xr : ent x r f) (ys : ent y s f) (xy : ent x y R)
    (back : ValueLE_d M s r) : x = y := by
  obtain ⟨_,_,fg⟩ := pf.1
  have hx := fg.input_mem_of_pairMember xr
  have hy := fg.input_mem_of_pairMember ys
  obtain ⟨d,hd,dis,add⟩ := remainder Z hw dst hy hx xy
  obtain ⟨t,_,dt⟩ := fg.2.2 _ hd
  have eq : d = o := by
    apply charge_zero Z hw pf dt (1+(1+1))
    intro n
    have hr := (pf.2.1 _ _ xr).1
    have hs := (pf.2.1 _ _ ys).1
    have ht := (pf.2.1 _ _ dt).1
    have near := sum_error hr ht hs (pf.2.2 _ _ _ _ _ _ xr dt ys dis add) n
    apply le_of_add_le_add_left (a := digit hr n)
    rw [← add_assoc]
    exact le_trans near.1 (add_le_add_left ((value_le hs hr).mp back n) _)
  exact dst.order.antisymm x y hx hy xy ((add.2 _ hx).mpr
    ⟨dst.order.refl _ hx,eq ▸ dst.bot_le x hx⟩)

include hw pf in
theoremₛ charge_reflects_zero (xr : ent x r f) (ys : ent y s f) (e : ValueEq_d M r s)
    (zero : y = o) : x = o := by
  apply charge_zero Z hw pf xr 1
  intro n
  have hr := (pf.2.1 _ _ xr).1
  have hs := (pf.2.1 _ _ ys).1
  have z : digit hs n = 0 := Pricing.mesh_zero Z ((pf.2.1 _ _ ys).2.1 zero _ _ (digit_entry hs n))
  have h := (value_le hr hs).mp e.1 n
  rwa [z,zero_add] at h

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
