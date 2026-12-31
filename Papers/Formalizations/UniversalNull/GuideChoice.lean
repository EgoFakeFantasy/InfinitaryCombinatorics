import Formalizations.UniversalNull.ChargeGuide
import Formalizations.UniversalNull.RateAgreement
import Formalizations.UniversalNull.NameChoice
import Formalizations.UniversalNull.ForceCharge
import Formalizations.UniversalNull.WeakExtension

/-! Choose a uniform extension of a state while retaining exact readings on rectangles selected by the generic. -/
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

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate GuideTest_d / guideTest_m (u t K h w B S o) bound in M using I₀ :=
  ⟪charge_sat_l(w,B,S,o,u) ∧ agrees_sat_l(t,h,u) ∧ carried_sat_l(B,S,K,u)⟫

def guideChoice : UnarySchema 7 := {code := closedₛ[guideTest_m_freeClosed] guideTest_m}

include hw od gen hb top ce inj full alg big inc nt req guide cross in
theoremₛ can_follow {v : (atD Ω).Domain} (vt : valD Ω t v) :
    ∃ u, GuideTest_d (interp ez) u v K' (e h) (e w) (e B) (e S) (e o) := by
  have hw' := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have src := (boolean_iff ez).mp (transfer_finite_boolean Z ez e inj full alg)
  have dst := (boolean_iff ez).mp (transfer_finite_boolean Z ez e inj full big)
  have ch := read_charge Z od gen hb top e ce nt vt
  have base := guide_base Z od gen e inj full req guide
  obtain_dep ⟨u,cu,ag,carry,_⟩ := extend_charge_carried ez hw' src dst
    (transfer_inclusion Z ez e inj full inc) ch base (by
      intro x y xy hit d hd m meet
      exact guide_compatible Z od gen hb e ce inj full req cross vt xy hit hd meet)
  exact ⟨u,cu,ag,carry⟩

def GuideView (D V b B S J u : M.Domain) : Prop :=
  ∀ Ω, Generic_d M D V D Ω → ∀ e : M.Domain → (atD Ω).Domain, chkD Ω e →
    Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ U, valD Ω u U → ∀ d p, ent d p J → Ω p → ∀ x a, BooleanZF.Meet_d pairs B S x d a →
      ∀ r, Entry_d (atD Ω) (e x) r U → Entry_d (atD Ω) (e a) r U

include hw od hb top alg big inc nt onto guide cross in
theoremₛ choose_guided :
    ∃ u, NamedCharge_d M w D V b B S o u ∧ NamedAgreement_d M D V b t h u ∧
      GuideView Z D V b B S J u := by
  obtain_dep ⟨K,nm⟩ := bounded_fibre_name Z hb (fun _ _ dp =>
    And.intro (guide.1 _ _ dp).1 (guide.1 _ _ dp).2.1)
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf hb h
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf hb B
  obtain_dep ⟨s,cs,ns,_⟩ := zf_check_l M zf hb S
  obtain_dep ⟨d,cd,nd,_⟩ := zf_check_l M zf hb o
  let ρ : Env M 7 := ⟨Surface.sp_cons t (Surface.sp_cons K (Surface.sp_cons l (Surface.sp_cons k (Surface.sp_cons a (Surface.sp_cons s (Surface.sp_cons d (Fin.elim0))))))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) := Fin.cases nt.1 (Fin.cases nm.1 (Fin.cases nl (Fin.cases nk (Fin.cases na (Fin.cases ns (Fin.cases nd (fun i => i.elim0)))))))
  obtain_dep ⟨u,nu,pick⟩ := choose_value Z od guideChoice ρ names
  have out (Ω) (gs : Generic_d M D V D Ω) (e : M.Domain → (atD Ω).Domain)
      (chk : chkD Ω e) (inj : Function.Injective e)
      (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y)
      (T' K' U) (vt : valD Ω t T') (vk : valD Ω K K') (vu : valD Ω u U) :
      GuideTest_d (interp (ezD gs)) U T' K' (e h) (e w) (e B) (e S) (e o) := by
    let η : Env (atD Ω) 7 := ⟨Surface.sp_cons T' (Surface.sp_cons K' (Surface.sp_cons (e h) (Surface.sp_cons (e w) (Surface.sp_cons (e B) (Surface.sp_cons (e S) (Surface.sp_cons (e o) (Fin.elim0))))))),fun _ => K'⟩
    have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) :=
      Fin.cases vt (Fin.cases vk (Fin.cases (chk _ _ cl) (Fin.cases (chk _ _ ck) (Fin.cases (chk _ _ ca) (Fin.cases (chk _ _ cs) (Fin.cases (chk _ _ cd) (fun i => i.elim0)))))))
    have zz := ezD gs
    have law (Y : (atD Ω).Domain) : Formula.satisfies (η.push Y) guideChoice.code.erase ↔
        GuideTest_d (interp zz) Y T' K' (e h) (e w) (e B) (e S) (e o) := by
      have eq : guideChoice.code.erase = guideTest_m :=
        Definitional.ClosedFormula.erase_of_open guideTest_m guideTest_m_freeClosed
      rw [eq]
      exact guideTest_sat_l (interp zz) zz.1 (η.push Y)
    obtain_dep ⟨r,good⟩ := can_follow Z hw od gs hb top e chk inj full alg big inc nt
      (fibre_value Z od gs hb nm e chk vk) guide cross vt
    exact (law _).mp (pick Ω gs η vals U vu ⟨r,(law _).mpr good⟩)
  refine ⟨u,force_charge Z od hb top enum onto nu ?_,
    force_agreement Z od hb top enum onto nt.1 nu ?_,?_⟩
  · intro Ω gs e chk inj full U vu
    obtain_dep ⟨T',vt⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
    obtain_dep ⟨K',vk⟩ := name_value_l (R := V) (z := D) (U := Ω) nm.1
    exact (out Ω gs e chk inj full _ _ _ vt vk vu).1
  · intro Ω gs e chk inj full T' U vt vu
    obtain_dep ⟨K',vk⟩ := name_value_l (R := V) (z := D) (U := Ω) nm.1
    exact (out Ω gs e chk inj full _ _ _ vt vk vu).2.1
  intro Ω gs e chk inj full U vu d p dp gp x a m r xr
  obtain_dep ⟨T',vt⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
  obtain_dep ⟨K',vk⟩ := name_value_l (R := V) (z := D) (U := Ω) nm.1
  exact (out Ω gs e chk inj full _ _ _ vt vk vu).2.2 _
    ((fibre_value Z od gs hb nm e chk vk _).mpr ⟨d,p,dp,gp,rfl⟩) _ _ _ xr
    (checked_meet Z (ezD gs) e inj full m)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
