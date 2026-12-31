import Formalizations.UniversalNull.InsideExtension
import Formalizations.UniversalNull.OccurrenceName

/-! Factor a generic for the regular-open completion through the original
two-step filter and locate the second generic in the *same* extension. -/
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
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
local_alias "A₂" => fun Y => M.mem Y B ∧ ∃ x, Ψ x ∧ M.mem x Y
local_alias "E₃" => extension_l M zf B O z (fun Y => M.mem Y B ∧ ∃ x, Ψ x ∧ M.mem x Y)
local_alias "second" => Second_generic_d M zf D V D (First_generic_d M D V Ψ) Ψ

include Z dst gen in
theoremₛ completion_over (reg : Regular_d M C S B O z) (alg : BooleanZF.Cba_d pairs B O z)
    (e : M.Domain → (E₃).Domain) (ce : ∀ a t, Check_d M C a t → Qval_d M B O z A₂ t (e a)) :
    Miso_over_d E₂ E₃ (Gval_d M C S C Ψ) (fun x a => e x = a) := by
  obtain_dep ⟨x,gx⟩ := gen.inhabited
  have hit : ∃ x, Ψ x ∧ M.mem x C := ⟨x,gx,(gen.proper x gx).1⟩
  have fam U := (reg.1 U).trans (show Ropen_d C S C U ↔ Ropen_d C S C U ∧ M.MemberSubset U C from
    ⟨fun op => ⟨op,fun p hp => (op.1 p hp).1⟩,And.left⟩)
  have order U W (hu : M.mem U B) (hw : M.mem W B) :=
    (reg.2.2 U W).trans (show _ ↔ M.MemberSubset U W from ⟨fun h => h.2.2,fun h => ⟨hu,hw,h⟩⟩)
  obtain_dep ⟨f,map,fi,fo,over⟩ :=
    ropen_extension_l zf dst (full_open Z C S) fam order alg.toBoolean_d reg.2.1 gen hit
  have gc : A₂ C := ⟨(reg.1 C).mpr (full_open Z C S),hit⟩
  exact ⟨f,map,fi,fo,fun a u => (over a u).trans
    (gval_check_map_l (boolean_order Z alg) zf (generic_completion Z dst reg gen) gc e ce a _)⟩

include Z ord names step dst gen in
theoremₛ factor_bridge (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (iso : Miso_over_d E₂ N₁ (Gval_d M C S C Ψ) (fun x a => ι x = a)) :
    ∃ e : M.Domain → (E₁).Domain,
      (∀ x t, Check_d M d x t → Qval_d M D V D first t (e x)) ∧
      (∀ a y, (E₁).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      ∃ Q L, Qval_d M D V D first A Q ∧ Qval_d M D V D first J L ∧
        Generic_d E₁ Q L Q (second Q L) ∧
      ∃ θ : (E₁).Domain → N₁.Domain, Function.Injective θ ∧
        (∀ a y, N₁.mem y (θ a) ↔ ∃ x, (E₁).mem x a ∧ θ x = y) ∧
        (∀ x, θ (e x) = ι x) ∧ ∃ G, ∀ y, N₁.mem y G ↔ ∃ p, second Q L p ∧ θ p = y := by
  have pre := factor_preorder Z ord names step enum onto
  obtain_dep ⟨g,_,Q,L,I',va,vj,_,co,gg,e,chk,old,inj',over⟩ :=
    two_step_factors_over_l ord zf step dst names.2.1 pre gen
  have ez := preserves_zfc_l ord Z g
  exact ⟨e,chk,old,inj',Q,L,va,vj,two_step_second_l ord zf step dst pre gen va vj,
    inside_extension ez co gg e ι (over.symm_l.trans_l iso)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
