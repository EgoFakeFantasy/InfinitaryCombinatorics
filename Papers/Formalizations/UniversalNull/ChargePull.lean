import Formalizations.UniversalNull.ForceCharge
import Formalizations.UniversalNull.Coordinates

/-! Pull a state back along an automorphism of the source Boolean algebra. -/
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

include Z in
theoremₛ charge_pull (aut : Aut_d M A R z l) (ch : Charge_d pairs w A R z t) :
    ∃ u, Charge_d pairs w A R z u ∧ Composite_d M l t u := by
  obtain_dep ⟨O,fs,ff⟩ := ch.1
  have fl := (aut_bij_l Z.1 (KP.exists_pair kp) aut).1.1
  obtainₛ u,fu,rule := ⟪t ∘ l⟫ via fl, ff
  have co : Composite_d M l t u := fun x y => (rule _ _).trans
    ⟨And.right,fun ⟨a,xa,ay⟩ => ⟨(aut.domain _ _ xa).1,a,xa,ay⟩⟩
  refine ⟨u,⟨⟨O,fs,fu⟩,?_,?_⟩,co⟩
  · intro x r xr
    obtain_dep ⟨a,xa,ar⟩ := (co _ _).mp xr
    obtain ⟨unit,zero,one⟩ := ch.2.1 _ _ ar
    refine ⟨unit,fun eq => zero ((aut.zero _ _ xa).mp eq),fun top => one ?_⟩
    intro b hb
    obtain_dep ⟨y,yb⟩ := aut.onto _ hb
    exact (aut.order _ _ _ _ yb xa).mp (top _ (aut.domain _ _ yb).1)
  intro x y d r s h xr ys dh m j
  obtain_dep ⟨a,xa,ar⟩ := (co _ _).mp xr
  obtain_dep ⟨b,yb,bs⟩ := (co _ _).mp ys
  obtain_dep ⟨c,dc,che⟩ := (co _ _).mp dh
  obtain_dep ⟨z',zz⟩ := aut.total z m.1
  have ez := (aut.zero _ _ zz).mp rfl
  subst z'
  refine ch.2.2 _ _ _ _ _ _ ar bs che ⟨m.1,?_⟩ ⟨(aut.domain _ _ dc).2,?_⟩
  · intro q hq
    obtain_dep ⟨p,pq⟩ := aut.onto _ hq
    exact (aut.order _ _ _ _ pq zz).symm.trans
      ((m.2 _ (aut.domain _ _ pq).1).trans (and_congr (aut.order _ _ _ _ pq xa) (aut.order _ _ _ _ pq yb)))
  intro q hq
  obtain_dep ⟨p,pq⟩ := aut.onto _ hq
  exact (aut.order _ _ _ _ dc pq).symm.trans
    ((j.2 _ (aut.domain _ _ pq).1).trans (and_congr (aut.order _ _ _ _ xa pq) (aut.order _ _ _ _ yb pq)))

include Z od gen inj full in
theoremₛ checked_aut (aut : Aut_d M A R z l) : Aut_d (atD Ω) (e A) (e R) (e z) (e l) := by
  have ez := ezD gen
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  have bi := aut_bij_l Z.1 (KP.exists_pair kp) aut
  refine aut_of_bij_l ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    ⟨image_injection_l e inj full bi.1,?_⟩ ?_ ?_
  · intro y hy
    obtain_dep ⟨a,ha,rfl⟩ := (full _ _).mp hy
    obtain_dep ⟨b,hb,ba⟩ := bi.2 _ ha
    exact ⟨e b,(image_member_l e inj full).mpr hb,(edge _ _ _).mp ba⟩
  · intro x y a b xa yb
    obtain_dep ⟨p,q,pq,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e inj full xa
    obtain_dep ⟨r,s,rs,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e inj full yb
    exact (edge _ _ _).symm.trans ((aut.order _ _ _ _ pq rs).trans (edge _ _ _))
  intro x a xa
  obtain_dep ⟨p,q,pq,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e inj full xa
  exact inj.eq_iff.trans ((aut.zero _ _ pq).trans inj.eq_iff.symm)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
