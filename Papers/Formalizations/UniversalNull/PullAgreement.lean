import Formalizations.UniversalNull.PullIntegral
import Formalizations.UniversalNull.RateAgreement
import Formalizations.UniversalNull.LargerRates

/-! An agreement with the recompleted base descends through a commuting square to the original checked charge. -/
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
open Samples.Disintegration Samples.Average Birth Samples.Mesh RandomInput
variable (reg : Forest.Regular_d M D V B S z) (alg : BooleanZF.Cba_d pairs B S z)
    (src : BooleanZF.Boolean_d pairs A R o) (dst : BooleanZF.Boolean_d pairs K L c)
    (hom : BooleanZF.Bh_d pairs A R o K L c h)
    (nt : NamedCharge_d M w D V b K L c t) (nu : NamedCharge_d M w D V b A R o u)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (view : NamedCompositeView Z (D := D) (V := V) b t h u)

include Z hw od hb top nt nu onto view in
theoremₛ pulled_agreement {F' : M.Domain}
    (base : Charge_d pairs w X Y z σ) (ext : Charge_d pairs w X₁ Y₁ z τ)
    (square : ∀ x y r, ent x y F → ent x r σ → ∃ a s,
      ent y a h ∧ ent x a F' ∧ ent x s τ ∧ ValueEq_d M r s)
    (first : ∃ d, Check_d M b τ d ∧ NamedAgreement_d M D V b d F' t) :
    ∃ a, Check_d M b σ a ∧ NamedAgreement_d M D V b a F u := by
  obtain_dep ⟨d,cd,ag⟩ := first
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb σ
  refine ⟨k,ck,force_agreement Z od hb top enum onto nk nu.1 ?_⟩
  intro Ω gs e chk inj full H K vh vk
  obtain_dep ⟨Q,vq⟩ := name_value_l (R := V) (z := D) (U := Ω) nt.1
  have good := read_agreement Z od hb top ag Ω gs e chk inj full _ _ (chk _ _ cd) vq
  have co := view Ω gs e chk inj full _ _ vq vk
  have ez := ezD gs
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  have eq := qval_unique_l vh (chk _ _ ck)
  subst H
  intro x y r xy xr
  obtain_dep ⟨i,j,ij,rfl,rfl⟩ := image_entry_pull_l kp ez.1 e inj full xy
  obtain_dep ⟨l,r,lr,li,rfl⟩ := image_entry_pull_l kp ez.1 e inj full xr
  obtain rfl := inj li
  obtain_dep ⟨a,s,ja,ia,is',rs⟩ := square _ _ _ ij lr
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  obtain_dep ⟨u,au,su⟩ := good _ _ _ ((edge _ _ _).mp ia) ((edge _ _ _).mp is')
  have hr := transfer_real Z ez e inj full hw nat (base.2.1 _ _ lr).1
  have hs := transfer_real Z ez e inj full hw nat (ext.2.1 _ _ is').1
  have hu := ((read_charge Z od gs hb top e chk nt vq).2.1 _ _ au).1
  exact ⟨u,(co _ _).mpr ⟨e a,(edge _ _ _).mp ja,au⟩,
    eq_chain ez nat hr hs hu (transfer_value_eq Z ez e inj full rs) su⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
