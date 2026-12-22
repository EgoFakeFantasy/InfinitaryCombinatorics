import Formalizations.UniversalNull.NamedCharge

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
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)
open Support Birth
variable {W₀' W₁' Λ Φ Ψ Δ Θ z₀ z₁ : M.Domain}
variable (e : M.Domain → (atD Ω).Domain) (ce : chkD Ω e)
    (inj : Function.Injective e)
    (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)

variable (aut : Aut_d M D V D l) (fix : ent b b l) (nt : NamedCharge_d M w D V b A R z t)
    (map : Nmap_d M l t u)

include Z aut fix map in
theoremₛ motion_hit (name : Name_d M D t) (pq : ent p q l) :
    ChargeAt_d M D V b t x p ↔ ChargeAt_d M D V b u x q := by
  have law a (ca : Check_d M b x a) :=
    let ρ : Env M 2 := ⟨Surface.sp_cons t (Surface.sp_cons a (Fin.elim0)),fun _ => D⟩
    let ξ : Env M 2 := ⟨Surface.sp_cons u (Surface.sp_cons a (Fin.elim0)),fun _ => D⟩
    have na := check_name_l M (check_range_l M zf) (aut.domain _ _ fix).1 ca
    have env : ∀ i, Name_d M D (ρ.bound i) := Fin.cases name (Fin.cases na (fun i => i.elim0))
    have move : ∀ i, Nmap_d M l (ρ.bound i) (ξ.bound i) := Fin.cases map (Fin.cases (aut_check_fixed_l zf aut fix ca) (fun i => i.elim0))
    aut_forces_closed_l zf aut chargeHit_m chargeHit_m_freeClosed ρ ξ env move pq
  constructor
  · rintro ⟨a,ca,h⟩
    exact ⟨a,ca,(law a ca).mp h⟩
  rintro ⟨a,ca,h⟩
  exact ⟨a,ca,(law a ca).mpr h⟩

include Z aut fix nt map in
theoremₛ motion_charge : NamedCharge_d M w D V b A R z u := by
  obtain_dep ⟨name,k,a,s,n,ck,ca,cs,cn,force⟩ := nt
  refine ⟨nmap_name_l M zf (fun _ _ h => (aut.domain _ _ h).2) map,k,a,s,n,ck,ca,cs,cn,?_⟩
  intro q hq _
  obtain_dep ⟨p,pq⟩ := aut.onto _ hq
  have hp := (aut.domain _ _ pq).1
  have check {x r} (c : Check_d M b x r) := check_name_l M (check_range_l M zf) (aut.domain _ _ fix).1 c
  have keep {x r} (c : Check_d M b x r) := aut_check_fixed_l zf aut fix c
  let ρ : Env M 5 := ⟨Surface.sp_cons t (Surface.sp_cons k (Surface.sp_cons a (Surface.sp_cons s (Surface.sp_cons n (Fin.elim0))))),fun _ => D⟩
  let ξ : Env M 5 := ⟨Surface.sp_cons u (Surface.sp_cons k (Surface.sp_cons a (Surface.sp_cons s (Surface.sp_cons n (Fin.elim0))))),fun _ => D⟩
  have env : ∀ i, Name_d M D (ρ.bound i) :=
    Fin.cases name (Fin.cases (check ck) (Fin.cases (check ca) (Fin.cases (check cs) (Fin.cases (check cn) (fun i => i.elim0)))))
  have mv : ∀ i, Nmap_d M l (ρ.bound i) (ξ.bound i) :=
    Fin.cases map (Fin.cases (keep ck) (Fin.cases (keep ca) (Fin.cases (keep cs) (Fin.cases (keep cn) (fun i => i.elim0)))))
  exact (aut_forces_closed_l zf aut chargeTest_m chargeTest_m_freeClosed ρ ξ env mv pq).mp
    (force _ hp (proper Z hp))

include Z hw in
theoremₛ translated_pool (sm : card N w) (sg : card G w) :
    ∃ H, card H w ∧ ∀ t, M.mem t H ↔ ∃ u, M.mem u N ∧ ∃ l, M.mem l G ∧ Nmap_d M l u t := by
  obtainₛ E,prod' := ⟪N × G⟫ using pairs
  obtainₛ H,dom,F,ff,read := ⟪p ∈ E ↦ t | ∃ u l, kpair_sat_l(p,u,l) ∧ nmap_sat_l(l,u,t)⟫ using pairs
  case total =>
    intro p hp
    obtain_dep ⟨u,_,l,_,k⟩ := (prod' _).mp hp
    obtain_dep ⟨t,m⟩ := nmap_exists_l M zf l u
    exact ⟨t,u,l,k,m⟩
  case unique =>
    rintro p _ t s ⟨u,l,k,m⟩ ⟨v,j,b',n⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k b'
    exact nmap_unique_l M Z.1 (check_ind_l M zf) _ _ _ _ m n
  have ran t : M.mem t H ↔ ∃ p, ent p t F :=
    (dom _).trans (exists_congr (fun _ => (read _ _).symm))
  refine ⟨H,CantorMass.trans Z (family_size Z ff ran)
    (ZF.countable_product_l pairs zf hw sm sg prod'),fun t => (dom _).trans ?_⟩
  constructor
  · rintro ⟨p,hp,u,l,key,m⟩
    obtain_dep ⟨v,hv,j,hj,k⟩ := (prod' _).mp hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key k
    exact ⟨u,hv,l,hj,m⟩
  rintro ⟨u,hu,l,hl,m⟩
  obtain_dep ⟨p,key⟩ := (pairs).total u l
  exact ⟨p,(prod' _).mpr ⟨u,hu,l,hl,key⟩,u,l,key,m⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
