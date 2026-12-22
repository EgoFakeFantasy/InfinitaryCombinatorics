import Formalizations.UniversalNull.ForestFilterName

/-! Real names remain reals after transport along an arbitrary regular
map. Both ground checks in the conclusion refer to the target top. -/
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

section
variable (M : Structure.{u})

set_predicate RealValue_d / realValue_m (w t) bound in M :=
  ⟪t ⊆ w⟫

set_predicate RealName_d / realName_m (w T R b t) in M :=
  ⟪name_sat_l(T,t) ∧ ∃ v, check_sat_l(b,w,v) ∧
    force_all_anchor_sat_l[⟨realValue_m,realValue_m_freeClosed⟩] (rowₛ[v,t],T,R,T)⟫
end

variable {J₀ z₀ : M.Domain} {Λ : M.Domain → Prop}
local_alias "target" => extension_l M zf C J₀ z₀ Λ

include Z in
theoremₛ stage_real (src : Cond_order_d M T R T) (dst : Cond_order_d M C J₀ z₀)
    (reg : Reg_map_d M T R T C J₀ z₀ F)
    (mapTop : ∀ d, ent b d F ↔ d = c)
    (generic : Generic_d M C J₀ z₀ Λ) (gc : Λ c)
    (e : M.Domain → (target).Domain)
    (check : ∀ x s, Check_d M c x s → Qval_d M C J₀ z₀ Λ s (e x))
    (real : RealName_d M w T R b t) (map : Nmap_d M F t s)
    {v : (target).Domain} (value : Qval_d M C J₀ z₀ Λ s v) :
    (target).MemberSubset v (e w) := by
  obtain_dep ⟨nt,u,cu,force⟩ := real
  have bg : Pull_generic_d M F Λ b := ⟨c,(mapTop c).mpr rfl,gc⟩
  have meet : ∃ a, Pull_generic_d M F Λ a := ⟨b,bg⟩
  have old := reg_generic_l src dst zf reg generic meet
  obtain_dep ⟨j,chk,_,_⟩ := check_map_l src zf old bg
  obtain_dep ⟨m,vals,all,inj⟩ := stage_extension_l src dst zf reg generic meet
  obtain_dep ⟨Y,ty⟩ := name_value_l (R := R) (z := T) (U := Pull_generic_d M F Λ) nt
  let E := extension_l M zf T R T (Pull_generic_d M F Λ)
  let ρ : Env M 2 := ⟨Surface.sp_cons u (Surface.sp_cons t Fin.elim0),fun _ => T⟩
  let ξ : Env E 2 := ((Definable.nilEnv Y).push Y).push (j w)
  have ev : ∀ i, Qval_d M T R T (Pull_generic_d M F Λ) (ρ.bound i) (ξ.bound i) :=
    Fin.cases (chk w u cu) (Fin.cases ty (fun i => i.elim0))
  have hb := old.proper b bg
  have sat := (forcing_closed_truth_l zf src old realValue_m realValue_m_freeClosed ρ ξ ev).mp
    ⟨b,bg,force b hb.1 hb.2⟩
  have sub : E.MemberSubset Y (j w) := (realValue_sat_l E ξ).mp sat
  obtain_dep ⟨q,cq,_⟩ := zf_check_l M zf (generic.proper c gc).1 w
  have cw := qval_unique_l (check w q cq) (vals (j w) u q (chk w u cu) (nmap_check_l zf mapTop cu cq))
  rw [cw,qval_unique_l value (vals Y t s ty map)]
  exact (subset_iff m inj all).mpr sub

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
