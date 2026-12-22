import Formalizations.UniversalNull.SyncFilter
import YesMetaZFC.Model.Forcing.Boolean.RegularExtension

/-! Extract the actual intermediate universe and generic set in any
isomorphic presentation of the forcing extension, preserving parameters. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Insertion
variable {C O N u v d α β γ : M.Domain}
local_alias "down" => Below_d M C S C
local_alias "cmp" => Cmp_d M C S C
local_alias "properC" => Insertion.proper Z
open RandomInput Guardrail.Prediction
variable {o ξ η θ r₀ r₁ a₀ a₁ : M.Domain}
local_alias "low" => Below_d M D V D
local_alias "full" => M.IsPowerSetOf

include Z in
theoremₛ inside_extension {Ω : M.Domain → Prop} (ord : Cond_order_d M D V D)
    (gen : Generic_d M D V D Ω)
    {N₁ : Structure.{u}} {I₁ : Type u} (r : I₁ → M.Domain) (ι : I₁ → N₁.Domain)
    (iso : Miso_over_d (extension_l M zf D V D Ω) N₁
      (fun x => Gval_d M D V D Ω (r x)) (fun x a => ι x = a)) :
    ∃ θ : M.Domain → N₁.Domain, Function.Injective θ ∧
      (∀ a y, N₁.mem y (θ a) ↔ ∃ x, M.mem x a ∧ θ x = y) ∧
      (∀ x, θ (r x) = ι x) ∧ ∃ G, ∀ y, N₁.mem y G ↔ ∃ p, Ω p ∧ θ p = y := by
  obtain_dep ⟨f,map,fi,fo,over⟩ := iso
  obtain_dep ⟨a,ga⟩ := gen.inhabited
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l ord zf gen ga
  obtain_dep ⟨t,nt⟩ := gname_exists_l zf (gen.proper a ga).1
  obtain_dep ⟨G,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
  have read := gname_value_l zf ord gen nt vg e chk
  refine ⟨f ∘ e,fi.comp inj,?_,?_,f G,?_⟩
  · intro b y
    obtain_dep ⟨v,rfl⟩ := fo y
    exact (map v (e b)).symm.trans ((all b v).trans
      (exists_congr fun x => and_congr Iff.rfl (fi.eq_iff).symm))
  · intro x
    exact ((over x (e (r x))).mp ((gval_check_map_l ord zf gen ga e chk _ _).mpr rfl)).symm
  intro y
  obtain_dep ⟨v,rfl⟩ := fo y
  exact (map v G).symm.trans ((read v).trans
    (exists_congr fun p => and_congr Iff.rfl (fi.eq_iff).symm))

variable (hw : M.IsOmega w) (py : full P w)
    (src : Cond_order_d M T R T) (hb : M.mem b T)
    (sys : System_d pairs w P X T R b D V)
    (ord : Cond_order_d M D V D) (top : ∀ p, M.mem p D → ent p d V)
    (names : FactorNames_d M D V A J j) (pool : Name_pool_d M D A j W)
    (step : Two_step_d M D V D d A J W C S) (dst : Cond_order_d M C S C)
    (ck : Check_d M d w K)
variable {Ψ : M.Domain → Prop} (gen : Generic_d M C S C Ψ)
local_alias "first" => First_generic_d M D V Ψ
local_alias "E₁" => extension_l M zf D V D (First_generic_d M D V Ψ)
local_alias "E₂" => extension_l M zf C S C Ψ

include Z ord names step in
theoremₛ factor_preorder (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    Forces_d M D V D (preord_m .newest (.bound 1)) (ord_env_l M A J) d := by
  apply forces_countable_l ord zf enum onto _ (preord_m_freeClosed _ _ rfl rfl) _
    (Fin.cases names.1 (Fin.cases names.2.1 (fun i => i.elim0))) step.base (properC step.base)
  intro Ω g gd ξ vals
  obtain_dep ⟨P',vp⟩ := name_value_l (R := V) (z := D) (U := Ω) names.2.2.1
  have ez := preserves_zfc_l ord Z g
  obtain_dep ⟨_,_,ran,_⟩ := read_random Z ord names g step.base gd (vals 0) (vals 1) vp
  exact (preord_sat_l ez.1 ξ .newest (.bound 1)).mpr (positive_preorder ez ran.2.1).1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
