import Formalizations.UniversalNull.CheckCharge
import Formalizations.UniversalNull.FibreName

/-! Form the new filter base in the actual extension and check compatibility using just the common stronger condition. -/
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

variable (M : Structure.{u}) in
set_predicate Guide_d / guide_m (D V B S o J) in M :=
  ⟪(∀ d p, entry_sat_l(d,p,J) → d ∈ B ∧ p ∈ D ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(d,o)) ∧
    (∀ p ∈ D, ∃ d, entry_sat_l(d,p,J)) ∧
    ∀ d p a q r, entry_sat_l(d,p,J) → entry_sat_l(a,q,J) → r ∈ D →
      entry_sat_l(r,p,V) → entry_sat_l(r,q,V) →
      ∃ x, entry_sat_l(x,r,J) ∧ entry_sat_l(x,d,S) ∧ entry_sat_l(x,a,S)⟫

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Crosses_d / crosses_m (D V b B S o t h J) in M using I₀ :=
  ⟪∀ x y, entry_sat_l(x,y,h) → ∀ p ∈ D, chargeAt_sat_l(D,V,b,t,x,p) →
    ∀ d q, entry_sat_l(d,q,J) → cmp_sat_l(D,V,D,p,q) →
      ∀ a, BooleanZF.meet_sat_d(B,S,y,d,a) → ¬ Formula.satisfies_extensionalEq_iff_eq(a,o)⟫

variable (guide : Guide_d M D V B S o J) (cross : Crosses_d pairs D V b B S o t h J)

include od gen inj full req guide in
theoremₛ guide_base : Birth.Base_d (atD Ω) (e B) (e S) (e o) K' := by
  refine ⟨?_,?_,?_,?_⟩
  · intro y hy
    obtain_dep ⟨d,p,dp,_,rfl⟩ := (req _).mp hy
    exact (image_member_l e inj full).mpr (guide.1 _ _ dp).1
  · intro ho
    obtain_dep ⟨d,p,dp,_,eo⟩ := (req _).mp ho
    exact (guide.1 _ _ dp).2.2 (inj eo)
  · obtain_dep ⟨p,gp⟩ := gen.inhabited
    obtain_dep ⟨d,dp⟩ := guide.2.1 _ (gen.proper _ gp).1
    exact ⟨e d,(req _).mpr ⟨d,p,dp,gp,rfl⟩⟩
  intro y hy v hv
  obtain_dep ⟨d,p,dp,gp,rfl⟩ := (req _).mp hy
  obtain_dep ⟨a,q,aq,gq,rfl⟩ := (req _).mp hv
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed _ _ gp gq
  obtain_dep ⟨x,xr,xd,xa⟩ := guide.2.2 _ _ _ _ _ dp aq (gen.proper _ gr).1 rp rq
  exact ⟨e x,(req _).mpr ⟨x,r,xr,gr,rfl⟩,(edge _ _ _).mp xd,(edge _ _ _).mp xa⟩

include od gen hb ce inj full req cross in
theoremₛ guide_compatible {v : (atD Ω).Domain} (vt : valD Ω t v)
    {x y d m : (atD Ω).Domain} (xy : Entry_d (atD Ω) x y (e h))
    (hit : ChargeHit_d (atD Ω) v x) (hd : newMem d K')
    (meet : BooleanZF.Meet_d (interp ez) (e B) (e S) y d m) : m ≠ e o := by
  obtain_dep ⟨u,a,ua,rfl,rfl⟩ := image_entry_pull_l kp (ez).1 e inj full xy
  obtain_dep ⟨w,q,wq,gq,rfl⟩ := (req _).mp hd
  obtain_dep ⟨p,gp,pos⟩ := (charge_hit_truth Z od gen hb e ce u vt).mpr hit
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed _ _ gp gq
  intro eq
  subst m
  exact cross u a ua p (gen.proper _ gp).1 pos w q wq ⟨r,⟨(gen.proper _ gr).1,
    (gen.proper _ gr).2,rp⟩,rq⟩ o (reflect_meet Z ez e inj full meet) rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
