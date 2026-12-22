import Formalizations.UniversalNull.RelativeForest
import Formalizations.UniversalNull.StepChoice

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
open Forest RandomInput Insertion
variable (ord : Cond_order_d M v L v) (hd : M.mem d v)
    (os : Cond_order_d M s R s) (hb : M.mem b s) (high : ∀ p, M.mem p s → ent p b R)
    (covers : ∀ r, M.mem r v → ∃ q, ent b q G ∧ ent r q L)
local_alias "At" => extension_l M zf v L v
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))

def forestChoice : UnarySchema (6+2) := {
  code := closedₛ[relativeForest_m_freeClosed] relativeForest_m }

def ForestValues (w s G R b v L d A T t : M.Domain) (ord : Cond_order_d M v L v) : Prop :=
  ∀ Γ, ∀ bg : Generic_d M v L v Γ, Γ d →
    ∀ ι : M.Domain → (At Γ).Domain, (∀ x r, Check_d M d x r → Qval_d M v L v Γ r (ι x)) →
    ∀ D' J' t', Qval_d M v L v Γ A D' → Qval_d M v L v Γ T J' → Qval_d M v L v Γ t t' →
    ∃ Y, (∀ y, (At Γ).mem y Y ↔ ∃ p, Γ p ∧ ι p = y) ∧
      RelativeForest_d (ip (preserves_zfc_l ord Z bg)) t' D' J' (ι w) (ι s) (ι G) (ι R) (ι b) Y

include hw ord hd os hb high covers in
theoremₛ relative_names (fg : fn G s v) :
    ∃ A T t, Name_d M v A ∧ Name_d M v T ∧ Name_d M v t ∧ ForestValues Z w s G R b v L d A T t ord := by
  obtain_dep ⟨Y,ny⟩ := gname_exists_l zf hd
  obtain_dep ⟨w₁,cw,nw,_⟩ := zf_check_l M zf hd w
  obtain_dep ⟨s₁,cs,ns,_⟩ := zf_check_l M zf hd s
  obtain_dep ⟨G₁,cG,nG,_⟩ := zf_check_l M zf hd G
  obtain_dep ⟨R₁,cR,nR,_⟩ := zf_check_l M zf hd R
  obtain_dep ⟨b₁,cb,nb,_⟩ := zf_check_l M zf hd b
  let ρ : Env M 6 := ⟨Surface.sp_cons w₁ (Surface.sp_cons s₁ (Surface.sp_cons G₁ (Surface.sp_cons R₁ (Surface.sp_cons b₁ (Surface.sp_cons Y (Fin.elim0)))))),fun _ => v⟩
  have names : ∀ i, Name_d M v (ρ.bound i) := Fin.cases nw (Fin.cases ns (Fin.cases nG (Fin.cases nR (Fin.cases nb (Fin.cases ny.1 (fun i => i.elim0))))))
  obtain_dep ⟨A,T,t,na,nt,nh,pick⟩ := choose_step Z ord forestChoice ρ names
  refine ⟨A,T,t,na,nt,nh,?_⟩
  intro Γ bg gd j check D' J' t' va vt vh
  obtain_dep ⟨ι,chk,all,inj⟩ := check_map_l ord zf bg gd
  have eq : j = ι := funext fun x => (gval_check_map_l ord zf bg gd j check x _).mp
    ((gval_check_map_l ord zf bg gd ι chk x _).mpr rfl)
  subst j
  obtain_dep ⟨Y',vy⟩ := name_value_l (R := L) (z := v) (U := Γ) ny.1
  have gs := gname_value_l zf ord bg ny vy ι chk
  have zn := preserves_zfc_l ord Z bg
  let η : Env (At Γ) 6 := ⟨Surface.sp_cons (ι w) (Surface.sp_cons (ι s) (Surface.sp_cons (ι G) (Surface.sp_cons (ι R) (Surface.sp_cons (ι b) (Surface.sp_cons Y' (Fin.elim0)))))),fun _ => Y'⟩
  have vals : ∀ i, Qval_d M v L v Γ (ρ.bound i) (η.bound i) :=
    Fin.cases (chk _ _ cw) (Fin.cases (chk _ _ cs) (Fin.cases (chk _ _ cG) (Fin.cases (chk _ _ cR) (Fin.cases (chk _ _ cb) (Fin.cases vy (fun i => i.elim0))))))
  have erase : forestChoice.code.erase = relativeForest_m :=
    Definitional.ClosedFormula.erase_of_open relativeForest_m relativeForest_m_freeClosed
  have law (X U x : (At Γ).Domain) :
      Formula.satisfies (((η.push U).push X).push x) forestChoice.code.erase ↔
      RelativeForest_d (ip zn) x X U (ι w) (ι s) (ι G) (ι R) (ι b) Y' := by
    rw [erase]
    exact relativeForest_sat_l (ip zn) zn.1 (((η.push U).push X).push x)
  obtain_dep ⟨X,U,x,spec⟩ := relative_forest Z hw os hb high covers zn ι inj all bg gs fg
  exact ⟨Y',gs,(law _ _ _).mp (pick Γ bg η vals _ _ _ va vt vh
    ⟨X,U,x,(law X U x).mpr spec⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
