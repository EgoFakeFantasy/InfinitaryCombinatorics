import Formalizations.UniversalNull.BitWindow
import Formalizations.UniversalNull.FactorBridge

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
variable (ord : Cond_order_d M v L v) (step : Two_step_d M v L v d A T U C K)
    (dst : Cond_order_d M C K C) (nt : Name_d M v T)
    {Ψ : M.Domain → Prop} (cg : Generic_d M C K C Ψ)
local_alias "first" => First_generic_d M v L Ψ
local_alias "Base" => extension_l M zf v L v first
local_alias "second" => Second_generic_d M zf v L v first Ψ
variable (bg : Generic_d M v L v first) (gd : first d)
    (ι : M.Domain → (Base).Domain)
    (chk : ∀ x t, Check_d M d x t → Qval_d M v L v first t (ι x))
    {D' J' : (Base).Domain} (va : Qval_d M v L v first A D') (vt : Qval_d M v L v first T J')

section
variable (M : Structure.{u})
set_predicate TreeLabel_d / treeLabel_m (t k x p) bound in M :=
  ⟪Forest.label_sat_l(t,k,x,p)⟫

attribute [local simp] treeLabel_m_freeClosed in
set_predicate LabelCondition_d / labelCondition_m (v L d k x p y) in M
    using (4 : Nat), treeLabel_m, treeLabel_m_freeClosed :=
  ⟪∃ q t, kpair_sat_l(y,q,t) ∧ ∃ r ∈ v, entry_sat_l(q,r,L) ∧
    ∃ i a b, check_sat_l(d,k,i) ∧ check_sat_l(d,x,a) ∧ check_sat_l(d,p,b) ∧
      force_at_anchor_sat_l(rowₛ[t,i,a,b],v,L,v,r,v)⟫
end

include ord bg chk in
theoremₛ label_truth {t' : (Base).Domain} (val : Qval_d M v L v first t t')
    (ck : Check_d M d k i) (cx : Check_d M d x a) (cp : Check_d M d p b) :
    let ρ : Env M 4 := ⟨Surface.sp_cons t (Surface.sp_cons i (Surface.sp_cons a (Surface.sp_cons b (Fin.elim0)))),fun _ => v⟩
    (∃ r, first r ∧ Forces_d M v L v treeLabel_m ρ r) ↔
      Label_d (Base) t' (ι k) (ι x) (ι p) := by
  let ρ : Env M 4 := ⟨Surface.sp_cons t (Surface.sp_cons i (Surface.sp_cons a (Surface.sp_cons b (Fin.elim0)))),fun _ => v⟩
  let η : Env (Base) 4 := ⟨Surface.sp_cons t' (Surface.sp_cons (ι k) (Surface.sp_cons (ι x) (Surface.sp_cons (ι p) (Fin.elim0)))),fun _ => t'⟩
  have vals : ∀ i, Qval_d M v L v first (ρ.bound i) (η.bound i) :=
    Fin.cases val (Fin.cases (chk _ _ ck) (Fin.cases (chk _ _ cx) (Fin.cases (chk _ _ cp)
      (fun i => i.elim0))))
  exact (forcing_closed_truth_l zf ord bg treeLabel_m treeLabel_m_freeClosed ρ η vals).trans
    (treeLabel_sat_l (Base) (preserves_zfc_l ord Z bg).1 η)

include ord step dst nt cg bg gd chk va vt in
theoremₛ condition_iff :
    (∃ y, Ψ y ∧ LabelCondition_d M v L d k x p y) ↔
      ∃ a, second D' J' a ∧ Label_d (Base) a (ι k) (ι x) (ι p) := by
  have recover := two_step_recover_l ord zf step dst cg va vt
  constructor
  · rintro ⟨y,gy,q,t,h,r,hr,qr,i,a,b,ci,ca,cb,force⟩
    obtain_dep ⟨_,q',t',Y,h',gq,val,yes⟩ := (recover y).mp gy
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M h h'
    exact ⟨Y,yes,(label_truth Z ord bg ι chk val ci ca cb).mp ⟨r,bg.upward _ _ gq hr qr,force⟩⟩
  rintro ⟨Y,yes,lab⟩
  obtain_dep ⟨y,q,t,hy,gq,yt,val⟩ := (two_step_fiber_l ord zf bg step gd va Y).mp yes.1
  obtain_dep ⟨i,ci,_⟩ := zf_check_l M zf step.base k
  obtain_dep ⟨a,ca,_⟩ := zf_check_l M zf step.base x
  obtain_dep ⟨b,cb,_⟩ := zf_check_l M zf step.base p
  obtain_dep ⟨r,gr,force⟩ := (label_truth Z ord bg ι chk val ci ca cb).mpr lab
  obtain_dep ⟨l,gl,lq,lr⟩ := bg.directed q r gq gr
  have hl := bg.proper _ gl
  obtain_dep ⟨u,ut,uy⟩ := two_step_lift_l ord zf step dst nt hy yt (r := l) ⟨hl.1,hl.2,lq⟩
  exact ⟨u,(recover u).mpr ⟨uy.1,l,t,Y,ut,gl,val,yes⟩,l,t,ut,r,(bg.proper r gr).1,lr,i,a,b,ci,ca,cb,force⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
