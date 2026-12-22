import Formalizations.UniversalNull.NamedCarry
import Formalizations.UniversalNull.ChargeTruth

/-! Positivity is preserved in both directions along the inclusion and survives a required meet. -/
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

include hw od hb top gen ce inj full inc nt nu agree in
theoremₛ agreement_hit_iff {T' U' : (atD Ω).Domain}
    (vt : valD Ω t T') (vu : valD Ω u U') (xy : ent x y h) :
    ChargeHit_d (atD Ω) T' (e x) ↔ ChargeHit_d (atD Ω) U' (e y) := by
  have ct := read_charge Z od gen hb top e ce nt vt
  have cu := read_charge Z od gen hb top e ce nu vu
  have hw' := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have ag := read_agreement Z od hb top agree _ gen e ce inj full _ _ vt vu
  have xy' := (image_entry_iff_l e inj full (KP.exists_pair kp) (ez).1 _ _ _).mp xy
  obtain_dep ⟨_,_,ff⟩ := ct.1
  obtain_dep ⟨_,_,gg⟩ := cu.1
  obtain_dep ⟨r,_,xr⟩ := ff.2.2 _ ((image_member_l e inj full).mpr (inc.1.1.input_mem_of_pairMember xy))
  obtain_dep ⟨s,ys,eq⟩ := ag _ _ _ xy' xr
  constructor
  · rintro ⟨r',xr',pos⟩
    have rr := ff.1.2 _ _ _ xr' xr
    subst r'
    exact ⟨s,ys,le_positive ez hw' (ct.2.1 _ _ xr).1 (cu.2.1 _ _ ys).1 eq.1 pos⟩
  rintro ⟨s',ys',pos⟩
  have ss := gg.1.2 _ _ _ ys' ys
  subst s'
  exact ⟨r,xr,le_positive ez hw' (cu.2.1 _ _ ys).1 (ct.2.1 _ _ xr).1 eq.2 pos⟩

include od hb top onto guide nu in
theoremₛ carried_hit (carry : NamedCarry_d pairs D V b B S J u) (dp : ent d p J)
    (m : BooleanZF.Meet_d pairs B S y d a) (hq : M.mem q D) (qp : ent q p V)
    (hit : ChargeAt_d M D V b u y q) : ChargeAt_d M D V b u a q := by
  apply (must_hit Z od hb top enum onto nu.1 hq).mpr
  intro Ω gs gq e chk inj full U vu
  obtain_dep ⟨r,yr,pos⟩ := (charge_hit_truth Z od gs hb e chk y vu).mp ⟨q,gq,hit⟩
  have gp := gs.upward _ _ gq (guide.1 _ _ dp).2.1 qp
  exact ⟨r,read_carry Z od gs hb e chk carry dp gp m vu _ yr,pos⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
