import Formalizations.UniversalNull.ForestRepresentation

/-! One refinement decides a uniform finite level on all old points, for all subsequent prefix generics. -/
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
    (top : ∀ p, M.mem p v → ent p d L)
local_alias "At" => extension_l M zf v L v
local_alias "ip" => fun {N : Structure.{u}} (z' : N.Models ZFC) =>
  kpair_interpretation_l N z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z')))
open Prefix
variable (names : ForestNames_d M w s G R b v L d A T t)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (prodX : M.IsCartesianProduct pairs X w P)
    {f₁ f₂ f₃ h₁ h₂ h₃ H₁ H₂ H₃ : M.Domain}
    (id : ∀ p q, ent p q g ↔ M.mem p v ∧ q = p)
    (pool : Name_pool_d M v A t U) (step : Two_step_d M v L v d A T U C K)
    (dst : Cond_order_d M C K C) (reg : Forest.Regular_d M C K Y O z)

variable (M : Structure.{u}) in
set_predicate TraceLevel_d / traceLevel_m (w P b r n) bound in M :=
  ⟪Forest.level_sat_l(w,P,b,r,n)⟫

def LevelAt (w P b v L d r p n : M.Domain) : Prop :=
  ∀ Ω, Generic_d M v L v Ω → Ω p → ∀ e : M.Domain → (At Ω).Domain,
    (∀ x a, Check_d M d x a → Qval_d M v L v Ω a (e x)) →
    ∀ u, Qval_d M v L v Ω r u → Forest.Level_d (At Ω) (e w) (e P) (e b) u (e n)

include hw py ord hd top names onto step dst in
theoremₛ decide_trace_level (hx : M.mem x C) :
    ∃ y p r n, Below_d M C K C y x ∧ KPair_d M y p r ∧ M.mem n w ∧ LevelAt Z w P b v L d r p n := by
  obtain_dep ⟨i,r,xi,hr,hi,ir⟩ := (step.conditions _).mp hx
  obtain_dep ⟨Ω,bg,gi⟩ := internal_generic_l ord enum onto hi.1 hi.2.1
  have gd := bg.upward _ _ gi hd (top _ hi.1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf bg gd
  have ez := preserves_zfc_l ord Z bg
  obtain_dep ⟨B',va⟩ := name_value_l (R := L) (z := v) (U := Ω) names.1
  obtain_dep ⟨_,vt⟩ := name_value_l (R := L) (z := v) (U := Ω) names.2.1
  obtain_dep ⟨_,vj⟩ := name_value_l (R := L) (z := v) (U := Ω) names.2.2.1
  obtain_dep ⟨_,_,P',_,_,_,power,_,_,_,_,sys,_⟩ :=
    forest_values Z ord hd names Ω bg gd e chk _ _ _ va vt vj
  obtain_dep ⟨u,vr⟩ := name_value_l (R := L) (z := v) (U := Ω)
    (show Name_d M v r from ⟨U,hr,step.closed⟩)
  have hu := (qval_mem_forcing_l ord zf bg vr va).mp ⟨i,gi,ir⟩
  obtain_dep ⟨_,n',hn',lev⟩ := (sys.2.1 u).mp hu
  obtain_dep ⟨n,hn,rfl⟩ := (full _ _).mp hn'
  have sub := ((checked_law Z ez e inj full hw py).2 P' power).1.1
  have level : Forest.Level_d (At Ω) (e w) (e P) (e b) u (e n) :=
    ⟨fun k hk off x hx => lev.1 k hk off x (sub x hx),
      fun k hk x hx y hy => lev.2 k hk x (sub x hx) y (sub y hy)⟩
  obtain_dep ⟨a,cw,_⟩ := zf_check_l M zf hd w
  obtain_dep ⟨c,cp,_⟩ := zf_check_l M zf hd P
  obtain_dep ⟨l,cb,_⟩ := zf_check_l M zf hd b
  obtain_dep ⟨j,cn,_⟩ := zf_check_l M zf hd n
  let ρ : Env M 5 := ⟨(Surface.sp_cons a (Surface.sp_cons c (Surface.sp_cons l (Surface.sp_cons r (Surface.sp_cons j Fin.elim0))))),fun _ => v⟩
  let ξ : Env (At Ω) 5 := ⟨(Surface.sp_cons (e w) (Surface.sp_cons (e P) (Surface.sp_cons (e b) (Surface.sp_cons u (Surface.sp_cons (e n) Fin.elim0))))),fun _ => u⟩
  have vals : ∀ i, Qval_d M v L v Ω (ρ.bound i) (ξ.bound i) :=
    (Fin.cases (chk _ _ cw) (Fin.cases (chk _ _ cp) (Fin.cases (chk _ _ cb) (Fin.cases vr (Fin.cases (chk _ _ cn) (fun i => i.elim0))))))
  obtain_dep ⟨q,gq,force⟩ := (forcing_closed_truth_l zf ord bg traceLevel_m
    traceLevel_m_freeClosed ρ ξ vals).mpr ((traceLevel_sat_l _ ez.1 ξ).mpr level)
  obtain_dep ⟨p,gp,pi,pq⟩ := bg.directed _ _ gi gq
  obtain ⟨hp,ne⟩ := bg.proper _ gp
  obtain_dep ⟨y,yp,yx⟩ := two_step_lift_l ord zf step dst names.2.1 hx xi (r := p) ⟨hp,ne,pi⟩
  refine ⟨y,p,r,n,yx,yp,hn,?_⟩
  intro Δ γ hit f check u' vr'
  let η : Env (At Δ) 5 := ⟨(Surface.sp_cons (f w) (Surface.sp_cons (f P) (Surface.sp_cons (f b) (Surface.sp_cons u' (Surface.sp_cons (f n) Fin.elim0))))),fun _ => u'⟩
  have vals' : ∀ i, Qval_d M v L v Δ (ρ.bound i) (η.bound i) :=
    (Fin.cases (check _ _ cw) (Fin.cases (check _ _ cp) (Fin.cases (check _ _ cb) (Fin.cases vr' (Fin.cases (check _ _ cn) (fun i => i.elim0))))))
  exact (traceLevel_sat_l _ (preserves_zfc_l ord Z γ).1 η).mp
    ((forcing_closed_truth_l zf ord γ traceLevel_m traceLevel_m_freeClosed ρ η vals').mp
      ⟨q,γ.upward _ _ hit (bg.proper _ gq).1 pq,force⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
