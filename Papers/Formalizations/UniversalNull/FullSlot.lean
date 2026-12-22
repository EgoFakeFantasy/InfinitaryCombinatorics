import Formalizations.UniversalNull.StepSection
import Formalizations.UniversalNull.MassDecision
import Formalizations.UniversalNull.DiagonalRect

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
open RandomInput
variable (names : FactorNames_d M D V A T t) (pool : Name_pool_d M D A t W)
    (step : Two_step_d M D V D b A T W C S) (enum : Nat → M.Domain)
    (onto : Function.Surjective enum) (cl : Clopen_d M w P X)
    (ck : Check_d M b w k) (cu : Check_d M b X u)

def exactExpansion : UnarySchema 4 :=
  {code := closedₛ RandomInput.expand_m (.bound 2) (.bound 3) (.bound 1) .newest}

theorem exactExpansionClosed : exactExpansion.code.erase.FreeClosed := exactExpansion.code.closed

variable (M : Structure.{u}) in
set_predicate Slot_d / slot_m (D V b A t k X C x) in M using
    (5 : Nat), exactExpansion.code.erase, exactExpansionClosed :=
  ⟪x ∈ C ∧ ∃ u s, check_sat_l(b,X,u) ∧ kpair_sat_l(x,b,s) ∧
    force_at_anchor_sat_l(rowₛ[s,u,k,t,A],D,V,D,b,D)⟫

def Spans (b w X t s : M.Domain) : Prop :=
  ∀ Ω, Generic_d M D V D Ω → ∀ e : M.Domain → (atD Ω).Domain, chkD Ω e →
    Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ P' Y, valD Ω t P' → valD Ω s Y → RandomInput.Expand_d (atD Ω) (e w) P' (e X) Y

set_option maxHeartbeats 500000 in
include Z od ck in
theoremₛ slot_spans (slot : Slot_d M D V b A t k X C x) (key : KPair_d M x b s)
    (na : Name_d M D A) (gb : Ω b) (gs : Generic_d M D V D Ω)
    (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e)
    {P' Y : (atD Ω).Domain} (vp : valD Ω t P') (vy : valD Ω s Y) :
    RandomInput.Expand_d (atD Ω) (e w) P' (e X) Y := by
  obtain_dep ⟨_,u,r,cu,xr,force⟩ := slot
  have same := (kpair_injective_l M xr key).2
  subst r
  obtain_dep ⟨A',va⟩ := name_value_l (R := V) (z := D) (U := Ω) na
  let ρ : Env M 5 := ⟨Surface.sp_cons s (Surface.sp_cons u (Surface.sp_cons k (Surface.sp_cons t (Surface.sp_cons A (Fin.elim0))))),fun _ => D⟩
  let ξ : Env (atD Ω) 5 := ⟨Surface.sp_cons Y (Surface.sp_cons (e X) (Surface.sp_cons (e w) (Surface.sp_cons P' (Surface.sp_cons A' (Fin.elim0))))),fun _ => Y⟩
  have vals : ∀ i, valD Ω (ρ.bound i) (ξ.bound i) :=
    Fin.cases vy (Fin.cases (chk _ _ cu) (Fin.cases (chk _ _ ck)
      (Fin.cases vp (Fin.cases va (fun i => i.elim0)))))
  exact (RandomInput.expand_sat_l (atD Ω) ξ (.bound 2) (.bound 3) (.bound 1) .newest).mp
    ((forcing_closed_truth_l zf od gs exactExpansion.code.erase exactExpansionClosed ρ ξ vals).mp
      ⟨b,gb,force⟩)

include Z hw py od names pool step onto cl ck in
theoremₛ full_slot (pos : ∃ x, M.mem x X) : ∃ x, Slot_d M D V b A t k X C x := by
  obtain_dep ⟨u,cu,nu,_⟩ := zf_check_l M zf step.base X
  have nk := check_name_l M (check_range_l M zf) step.base ck
  let ρ : Env M 4 := ⟨Surface.sp_cons u (Surface.sp_cons k (Surface.sp_cons t (Surface.sp_cons A (Fin.elim0)))),fun _ => D⟩
  have env : ∀ i, Name_d M D (ρ.bound i) :=
    Fin.cases nu (Fin.cases nk (Fin.cases names.2.2.1 (Fin.cases names.1 (fun i => i.elim0))))
  have ne := proper Z step.base
  have ex : Forces_d M D V D
      (.existsE (.conj (.mem .newest (Term.bound (3 : Fin 4)).weaken) exactExpansion.code.erase)) ρ b := by
    apply forces_countable_l od zf enum onto
      (.existsE (.conj (.mem .newest (Term.bound (3 : Fin 4)).weaken) exactExpansion.code.erase))
      ⟨⟨rfl,rfl⟩,exactExpansionClosed⟩ ρ env step.base ne
    intro Ω gs gb ξ val
    obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs gb
    have ez := ezD gs
    obtain_dep ⟨T',vt⟩ := name_value_l (R := V) (z := D) (U := Ω) names.2.1
    have rand := Prefix.read_full_random Z od gs e hw py names inj full step.base gb (val 3) vt (val 2)
    have law := checked_law Z ez e inj full hw py
    have power := rand.2.1.1
    obtain_dep ⟨Y,exp,cy,_,ny,_⟩ := (law.2 _ power).2 (e X) (check_clopen e inj full cl)
    obtain_dep ⟨x,hx⟩ := pos
    refine ⟨Y,(rand.1 Y).mpr ⟨meas_open ez law.1 power (open_of_clopen cy),
      ny.mpr ⟨e x,(image_member_l e inj full).mpr hx⟩⟩,?_⟩
    apply (RandomInput.expand_sat_l (atD Ω) (ξ.push Y) (.bound 2) (.bound 3) (.bound 1) .newest).mpr
    change RandomInput.Expand_d (atD Ω) (ξ.bound 1) (ξ.bound 2) (ξ.bound 0) Y
    have ew : ξ.bound 1 = e w := qval_unique_l (val 1) (chk w k ck)
    have eu : ξ.bound 0 = e X := qval_unique_l (val 0) (chk X u cu)
    rw [ew,eu]
    exact exp
  obtain_dep ⟨s,x,_,xs,hx,ok⟩ := two_step_witness_l od Z exactExpansion ρ 3 env step pool
    (p := b) (below_refl_l od step.base ne) ex
  have eq : ρ.push s = (⟨Surface.sp_cons s ρ.bound,fun _ => D⟩ : Env M 5) := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
  rw [eq] at ok
  exact ⟨x,hx,u,s,cu,xs,ok⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
