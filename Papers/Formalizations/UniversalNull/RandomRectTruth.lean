import Formalizations.UniversalNull.RandomSplit

/-! Evaluate a rectangle and bring a refinement of the second component
back to a genuine stronger two-step condition. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open Guardrail.Prediction
open YesMetaZFC.SetTheory.Internal


variable {Ω : M.Domain → Prop} (ord : Cond_order_d M B R B) (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
include Z ord gen

theoremₛ rect_truth {A' w' U' s' : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vk : Qval_d M B R B Ω k w')
    (vu : Qval_d M B R B Ω u U') (vs : Qval_d M B R B Ω s s') :
    (∃ p, Ω p ∧ Rect_d M B R A k u p s) ↔ InsideTree_d Ext A' w' U' s' := by
  let ρ : Env M 4 := ⟨Surface.sp_cons s (Surface.sp_cons u
    (Surface.sp_cons k (Surface.sp_cons A Fin.elim0))),fun _ => B⟩
  let ξ : Env Ext 4 := ⟨Surface.sp_cons s' (Surface.sp_cons U'
    (Surface.sp_cons w' (Surface.sp_cons A' Fin.elim0))),fun _ => A'⟩
  have vals : ∀ i, Qval_d M B R B Ω (ρ.bound i) (ξ.bound i) := Fin.cases vs
    (Fin.cases vu (Fin.cases vk (Fin.cases va (fun i => Fin.elim0 i))))
  exact (forcing_closed_truth_l zf ord gen insideTree.code.erase insideClosed ρ ξ vals).trans
    (insideTree_sat_l Ext ξ (.bound 3) (.bound 2) (.bound 1) .newest)

theoremₛ realize_rect (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (hx : M.mem x C) (xp : KPair_d M x p s) (gp : Ω p)
    {A' T' w' U' s' v' : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T')
    (vk : Qval_d M B R B Ω k w') (vu : Qval_d M B R B Ω u U')
    (vs : Qval_d M B R B Ω s s') (le : Entry_d Ext v' s' T')
    (inside : InsideTree_d Ext A' w' U' v') :
    ∃ y q a, Below_d M C S C y x ∧ KPair_d M y q a ∧ Rect_d M B R A k u q a := by
  obtain_dep ⟨j,r,a,jr,gr,value,jx,_⟩ := two_step_common_l ord zf gen step big va vt
    hx hx xp xp gp gp vs vs inside.1 le le
  obtain_dep ⟨d,gd,ok⟩ := (rect_truth Z ord gen va vk vu value).mpr inside
  obtain_dep ⟨q,gq,qr,qd⟩ := gen.directed r d gr gd
  obtain ⟨hq,ne⟩ := gen.proper q gq
  obtain_dep ⟨y,yq,yj⟩ := two_step_lift_l ord zf step big (qval_name_l vt) jx.1 jr
    (r := q) ⟨hq,ne,qr⟩
  let ρ : Env M 4 := ⟨Surface.sp_cons a (Surface.sp_cons u
    (Surface.sp_cons k (Surface.sp_cons A Fin.elim0))),fun _ => B⟩
  have names : ∀ i, Name_d M B (ρ.bound i) := Fin.cases (qval_name_l value)
    (Fin.cases (qval_name_l vu) (Fin.cases (qval_name_l vk)
      (Fin.cases (qval_name_l va) (fun i => Fin.elim0 i))))
  exact ⟨y,q,a,below_trans_l big hx yj jx,yq,
    (forces_closed_regular_l ord zf insideTree.code.erase insideClosed ρ names).1 d q
      (gen.proper d gd).1 ⟨hq,ne,qd⟩ ok⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
