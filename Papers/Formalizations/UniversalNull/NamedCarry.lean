import Formalizations.UniversalNull.GuideChoice

/-! The extension is forced to give the same real code to an old event and its intersection with each generic requirement. -/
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
variable (alg : BooleanZF.Cba_d pairs A R z) (big : BooleanZF.Cba_d pairs B S o)
    (inc : Inclusion_d pairs A R z B S o h)
    (nt : NamedCharge_d M w D V b A R z t)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {K' : (atD Ω).Domain}
    (req : ∀ y, (atD Ω).mem y K' ↔ ∃ d p, ent d p J ∧ Ω p ∧ e d = y)
local_alias "ez" => preserves_zfc_l od Z gen
local_alias "newMem" => (atD Ω).mem
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) (ez).1
variable (guide : Guide_d M D V B S o J) (cross : Crosses_d pairs D V b B S o t h J)
variable (nu : NamedCharge_d M w D V b B S o u)
    (agree : NamedAgreement_d M D V b t h u)
    (keep : GuideView Z D V b B S J u)

section
variable (M : Structure.{u})
set_predicate SameEntry_d / sameEntry_m (u x a) bound in M :=
  ⟪∀ r, entry_sat_l(x,r,u) → entry_sat_l(a,r,u)⟫
set_predicate NamedEntry_d / namedEntry_m (D V b u p x a) in M :=
  ⟪∃ v s, check_sat_l(b,x,v) ∧ check_sat_l(b,a,s) ∧
    force_closed_read_l[⟨sameEntry_m,sameEntry_m_freeClosed⟩] (rowₛ[u,v,s],D,V,D,p,D)⟫
end
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate NamedCarry_d / namedCarry_m (D V b B S J u) in M using I₀ :=
  ⟪∀ d p, entry_sat_l(d,p,J) → ∀ x a, BooleanZF.meet_sat_d(B,S,x,d,a) →
    namedEntry_sat_l(D,V,b,u,p,x,a)⟫

include od hb top onto guide nu keep in
theoremₛ force_carry : NamedCarry_d pairs D V b B S J u := by
  intro d p dp x a m
  obtain_dep ⟨v,cv,nv,_⟩ := zf_check_l M zf hb x
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf hb a
  refine ⟨v,s,cv,cs,?_⟩
  let ρ : Env M 3 := ⟨Surface.sp_cons u (Surface.sp_cons v (Surface.sp_cons s (Fin.elim0))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) := Fin.cases nu.1 (Fin.cases nv (Fin.cases ns (fun i => i.elim0)))
  have hp := (guide.1 _ _ dp).2.1
  apply forces_countable_l od zf enum onto sameEntry_m sameEntry_m_freeClosed ρ names hp (proper Z hp)
  intro Ω gs gp η val
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (top _ hp))
  apply (sameEntry_sat_l (atD Ω) (ezD gs).1 η).mpr
  change SameEntry_d (atD Ω) (η.bound 0) (η.bound 1) (η.bound 2)
  have ex : η.bound 1 = e x := qval_unique_l (val 1) (chk _ _ cv)
  have ea : η.bound 2 = e a := qval_unique_l (val 2) (chk _ _ cs)
  rw [ex,ea]
  exact keep _ gs e chk inj full _ (val 0) d p dp gp x a m

include od gen hb ce in
theoremₛ read_carry (carry : NamedCarry_d pairs D V b B S J u)
    (dp : ent d p J) (gp : Ω p) (m : BooleanZF.Meet_d pairs B S x d a)
    {U : (atD Ω).Domain} (vu : valD Ω u U) : SameEntry_d (atD Ω) U (e x) (e a) := by
  obtain_dep ⟨v,s,cv,cs,force⟩ := carry _ _ dp _ _ m
  let ρ : Env M 3 := ⟨Surface.sp_cons u (Surface.sp_cons v (Surface.sp_cons s (Fin.elim0))),fun _ => D⟩
  let η : Env (atD Ω) 3 := ⟨Surface.sp_cons U (Surface.sp_cons (e x) (Surface.sp_cons (e a) (Fin.elim0))),fun _ => U⟩
  have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) := Fin.cases vu (Fin.cases (ce _ _ cv) (Fin.cases (ce _ _ cs) (fun i => i.elim0)))
  exact (sameEntry_sat_l (atD Ω) (ezD gen).1 η).mp
    ((forcing_closed_truth_l zf od gen sameEntry_m sameEntry_m_freeClosed ρ η vals).mp ⟨p,gp,force⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
