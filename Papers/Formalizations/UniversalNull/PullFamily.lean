import Formalizations.UniversalNull.PullState
import Formalizations.UniversalNull.FixedMotion
import YesMetaZFC.SetTheory.CollectionChoice
import Formalizations.UniversalNull.ChargeFamily

/-! Turn orbit-wise possible positivity of one state into a countable family inside the model. -/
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
open Samples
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
variable (left : Projection_d pairs C S P W f) (alg : BooleanZF.Cba_d pairs A R z)
    (part : PositivePart_d M A R z C S) (act : Action_d pairs A R J U)
    (sec : Section_d pairs C S P W f I)
    (fix : ∀ p, M.mem p C → (M.mem p U ↔ ∃ i, ent i p I))

variable (M : Structure.{u}) in
set_predicate PulledName_d / pulledName_m (u l w D V b A R z t) bound in M :=
  ⟪namedCharge_sat_l(w,D,V,b,A,R,z,u) ∧
    ∀ x y, entry_sat_l(x,y,l) → ∀ p ∈ D, (chargeAt_sat_l(D,V,b,u,x,p) ↔ chargeAt_sat_l(D,V,b,t,y,p))⟫

include Z od hb top alg act in
theoremₛ collect_pulled (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (nt : NamedCharge_d M w D V b A R z t) :
    ∃ N F, (∀ u, M.mem u N ↔ ∃ l, ent l u F) ∧
      (∀ l, M.mem l J → ∃ u, ent l u F) ∧
      (∀ l u, ent l u F → M.mem l J ∧ PulledName_d M u l w D V b A R z t) ∧ card N J := by
  let ρ := ((((((((Definable.nilEnv w).push t).push z).push R).push A).push b).push V).push D).push w
  let φ : BinarySchema 8 := {code := closedₛ[pulledName_m_freeClosed] pulledName_m}
  have read l u : φ.denote ρ l u ↔ PulledName_d M u l w D V b A R z t :=
    readₛ pulledName_sat_l M Z.1 ((ρ.push l).push u)
  obtain_dep ⟨Y,F,ff,law⟩ := ZFC.collect_choice_l pairs Z φ ρ J (by
    intro l hl
    obtain_dep ⟨bi,move⟩ := act.1 l hl
    obtain_dep ⟨u,h⟩ := choose_pulled Z od hb top enum onto (preserve_bottom Z alg bi move) nt
    exact ⟨u,(read _ _).mpr h⟩)
  obtainₛ N,ran := ⟪ranₛ(F)⟫ via ff.1,ff.2.1
  exact ⟨N,F,ran,fun l hl => (ff.2.2 _ hl).imp fun _ h => h.2,
    fun l u lu => ⟨ff.input_mem_of_pairMember lu,(read _ _).mp (law _ _ lu)⟩,family_size Z ff ran⟩

include od hb top left alg part act sec fix in
theoremₛ orbit_cover (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (small : card J w) (nt : NamedCharge_d M w D V b A R z t)
    (upper : ∀ x, M.mem x C → ∀ p, M.mem p D → ChargeAt_d M D V b t x p →
      ∃ i j, ent x i f ∧ ent p j g ∧ ent j i W)
    (possible : ∀ x, M.mem x C → ∃ l, M.mem l J ∧ ∃ y, ent x y l ∧
      ∃ p, M.mem p D ∧ ChargeAt_d M D V b t y p) :
    ∃ N, ChargeCover_d pairs w D V b A R z C W f g N := by
  obtain_dep ⟨N,F,ran,allF,law,size⟩ := collect_pulled Z od hb top alg act enum onto nt
  refine ⟨N,?_,CantorMass.trans Z size small,?_,?_,?_⟩
  · obtain_dep ⟨l,hl,_⟩ := act.2.1 _ alg.bot_mem
    obtain_dep ⟨u,lu⟩ := allF _ hl
    exact ⟨u,(ran _).mpr ⟨l,lu⟩⟩
  · intro u hu
    obtain_dep ⟨l,lu⟩ := (ran _).mp hu
    exact (law _ _ lu).2.1
  · intro u hu x hx p hp pos
    obtain_dep ⟨l,lu⟩ := (ran _).mp hu
    obtain_dep ⟨hl,_,read⟩ := law _ _ lu
    have aut := preserve_bottom Z alg (act.1 l hl).1 (act.1 l hl).2
    obtain_dep ⟨xa,nx⟩ := (part.1 _).mp hx
    obtain_dep ⟨y,xy⟩ := aut.total x xa
    have hy := (part.1 y).mpr ⟨(aut.domain _ _ xy).2,fun eq => nx ((aut.zero _ _ xy).mpr eq)⟩
    obtain_dep ⟨i,j,yi,pj,ji⟩ := upper _ hy _ hp ((read _ _ xy _ hp).mp pos)
    obtain_dep ⟨k,_,xk⟩ := left.1.2.2 _ hx
    have yk := fixed_under Z left alg part act sec fix hl hx hy xy xk
    exact ⟨k,j,xk,pj,(left.1.1.2 _ _ _ yi yk) ▸ ji⟩
  intro x hx
  obtain_dep ⟨l,hl,y,xy,p,hp,pos⟩ := possible _ hx
  obtain_dep ⟨u,lu⟩ := allF _ hl
  exact ⟨u,(ran _).mpr ⟨l,lu⟩,p,hp,((law _ _ lu).2.2 _ _ xy _ hp).mpr pos⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
