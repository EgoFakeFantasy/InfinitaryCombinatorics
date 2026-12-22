import Formalizations.UniversalNull.SamplerName
import Formalizations.UniversalNull.RandomRect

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
open Forest RandomInput
variable {Γ₀ : M.Domain → Prop} (src : Cond_order_d M e V e) (g₀ : Generic_d M e V e Γ₀)
local_alias "Start" => extension_l M zf e V e Γ₀
variable (gb : Γ₀ b) (ι : M.Domain → (Start).Domain)
    (chk : ∀ x a, Check_d M b x a → Qval_d M e V e Γ₀ a (ι x))
    (full : ∀ x y, (Start).mem y (ι x) ↔ ∃ r, M.mem r x ∧ ι r = y)
    (inj : Function.Injective ι) {L' : (Start).Domain} (vl : Qval_d M e V e Γ₀ t L')
local_alias "zs" => preserves_zfc_l src Z g₀
local_alias "im" => image_member_l ι inj full

section
variable (M : Structure.{u})
set_predicate ConstantBit_d / constantBit_m (f m a n v) bound in M :=
  ⟪∀ x y, entry_sat_l(x,y,f) → CantorMass.agree_sat_l(m,a,x) → (n ∈ y ↔ n ∈ v)⟫
/- The check names are based at b. Every generic through p must
contain b as well as the condition deciding the displayed formula. -/
attribute [local simp] constantBit_m_freeClosed in
set_predicate BitWindow_d / bitWindow_m (e V b t m a n v p) in M
    using (5 : Nat), constantBit_m, constantBit_m_freeClosed :=
  ⟪entry_sat_l(p,b,V) ∧ ∃ q ∈ e, entry_sat_l(p,q,V) ∧ ∃ s x i z, check_sat_l(b,m,s) ∧ check_sat_l(b,a,x) ∧ check_sat_l(b,n,i) ∧ check_sat_l(b,v,z) ∧
    force_at_anchor_sat_l(rowₛ[t,s,x,i,z],e,V,e,q,e)⟫
end

include src g₀ gb chk vl in
theoremₛ bit_window_iff :
    (∃ p, Γ₀ p ∧ BitWindow_d M e V b t m a n v p) ↔
      ConstantBit_d (Start) L' (ι m) (ι a) (ι n) (ι v) := by
  have same s x i z (cs : Check_d M b m s) (cx : Check_d M b a x)
      (ci : Check_d M b n i) (cz : Check_d M b v z) :=
    let ρ : Env M 5 := ⟨Surface.sp_cons t (Surface.sp_cons s (Surface.sp_cons x (Surface.sp_cons i (Surface.sp_cons z (Fin.elim0))))),fun _ => e⟩
    let ξ : Env (Start) 5 := ⟨Surface.sp_cons L' (Surface.sp_cons (ι m) (Surface.sp_cons (ι a) (Surface.sp_cons (ι n) (Surface.sp_cons (ι v) (Fin.elim0))))),fun _ => L'⟩
    have vals : ∀ j, Qval_d M e V e Γ₀ (ρ.bound j) (ξ.bound j) :=
      Fin.cases vl (Fin.cases (chk _ _ cs) (Fin.cases (chk _ _ cx) (Fin.cases (chk _ _ ci) (Fin.cases (chk _ _ cz) (fun i => i.elim0)))))
    (forcing_closed_truth_l zf src g₀ constantBit_m constantBit_m_freeClosed ρ ξ vals).trans
      (constantBit_sat_l (Start) (zs).1 ξ)
  constructor
  · rintro ⟨p,gp,_,q,hq,pq,s,x,i,z,cs,cx,ci,cz,h⟩
    exact (same s x i z cs cx ci cz).mp ⟨q,g₀.upward p q gp hq pq,h⟩
  intro h
  have hb := (g₀.proper b gb).1
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf hb m
  obtain_dep ⟨x,cx,_⟩ := zf_check_l M zf hb a
  obtain_dep ⟨i,ci,_⟩ := zf_check_l M zf hb n
  obtain_dep ⟨z,cz,_⟩ := zf_check_l M zf hb v
  obtain_dep ⟨p,gp,force⟩ := (same s x i z cs cx ci cz).mpr h
  obtain_dep ⟨q,gq,qb,qp⟩ := g₀.directed b p gb gp
  exact ⟨q,gq,qb,p,(g₀.proper _ gp).1,qp,s,x,i,z,cs,cx,ci,cz,force⟩

include src g₀ vl in
theoremₛ bit_window_value (hb : M.mem b e) (gp : Γ₀ p) (pin : BitWindow_d M e V b t m a n v p)
    (check : ∀ x s, Check_d M b x s → Qval_d M e V e Γ₀ s (ι x)) :
    ConstantBit_d (Start) L' (ι m) (ι a) (ι n) (ι v) :=
  (bit_window_iff Z src g₀ (g₀.upward _ _ gp hb pin.1) ι check vl).mp ⟨p,gp,pin⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
