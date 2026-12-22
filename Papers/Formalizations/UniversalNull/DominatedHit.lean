import Formalizations.UniversalNull.DominatedMarks
import Formalizations.UniversalNull.ClopenTests

/-! Generic positivity is confined to the event dominating the masked moments. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

open Forest Insertion Samples.Disintegration
variable (ord : Cond_order_d M D R D) (reg : Forest.Regular_d M D R B S z)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)

    (ba : Cba_d pairs A E o)
    (nt : NamedCharge_d M w D R b A E o t)
    (nu : NamedCharge_d M w D R b A E o u)
local_alias "atD" => extension_l M zf D R D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "valD" => Qval_d M D R D
local_alias "ezD" => preserves_zfc_l ord Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D R D Ω s (e x)
open Samples.Pricing
open Compression Samples.Disintegration RandomInput
variable (nc : NamedCharge_d M w D R b C L c v)
    (ta : TruthDigits_d M w D R b t A B T)
    (tb : TruthDigits_d M w D R b v C B U) (hy : M.mem y C)
variable (pr : Probability_d pairs w B S z σ) (exh : Exhaustive_d pairs w B S z σ)
    (tests : TestAlgebra_d pairs B S z Q) (neg : NegClosed_d pairs B S z Q) (hd : M.mem d B)
    (bd : ∀ W, M.mem W Q → ∃ r s c, MaskedMoment_d pairs w D R b B S z σ t x W r ∧
      Meet_d pairs B S W d c ∧ ent c s σ ∧ ValueLE_d M r s)

include hw hx ord reg onto hb top alg nt pr exh tests neg hd bd in
theoremₛ dominated_hit {Γ : M.Domain → Prop} (gs : Generic_d M D R D Γ)
    (e : M.Domain → (atD Γ).Domain) (chk : chkD Γ e) (inj : Function.Injective e)
    (all : ∀ a y, (atD Γ).mem y (e a) ↔ ∃ q, M.mem q a ∧ e q = y)
    {H : (atD Γ).Domain} (vh : valD Γ t H) (hit : ChargeHit_d (atD Γ) H (e x)) :
    ∃ p, Γ p ∧ M.mem p d := by
  obtain_dep ⟨T,ta,inner⟩ := supported_marks Z hw alg hx ord reg enum onto hb top nt pr exh tests neg hd bd
  obtain_dep ⟨r,xr,pos⟩ := hit
  have hr := ((read_charge Z ord gs hb top e chk nt vh).2.1 _ _ xr).1
  have nat := image_omega_kp_l e inj all zf (ZF.modelsKP (ZFC.models_zf_l (ezD gs))) hw
  obtain_dep ⟨n,k,i,j,nk,ik,ji⟩ := large_reading (ezD gs) nat hr pos
  obtain_dep ⟨m,hm,rfl⟩ := (all _ _).mp (hr.1.input_mem_of_pairMember nk)
  obtain_dep ⟨a,ha,rfl⟩ := (all _ _).mp (hr.1.output_mem_of_pairMember nk)
  obtain_dep ⟨u,ua,rfl⟩ := (all _ _).mp ik
  obtain_dep ⟨v,vu,_⟩ := (all _ _).mp ji
  obtain_dep ⟨X,_,mx,_⟩ := ta.1 _ hx _ hm _ ha
  obtain_dep ⟨p,gp,px⟩ := (read_true_digit Z ord gs hb top ta e chk inj all vh hx hm ha mx).mp
    ⟨r,xr,nk⟩
  exact ⟨p,gp,((reg.2.2 _ _).mp (inner _ hm _ ha _ _ ua vu _ mx)).2.2 p px⟩

include hw reg alg in
theoremₛ negative_clopens (rand : Full_d pairs w P D R)
    (read : ∀ a, M.mem a Q ↔ M.mem a B ∧ ∃ X, Clopen_d M w P X ∧
      Represents_d pairs w P D X a) : NegClosed_d pairs B S z Q := by
  intro a aq y ay
  obtain ⟨ab,X,cx,xr⟩ := (read _).mp aq
  obtainₛ Y,cut := ⟪x ∈ P | ¬ x ∈ X⟫
  have cy := clopen_diff Z hw (CantorMass.full hw P) cx cut
  have mx := meas_open Z hw rand.2.1.1 (open_of_clopen cx)
  have my := meas_open Z hw rand.2.1.1 (open_of_clopen cy)
  obtain_dep ⟨c,op,yr⟩ := event_of_meas Z hw rand my
  have n := event_negation Z hw rand reg alg ab ((reg.1 _).mpr op) mx cut xr yr
  obtain rfl := ay.unique_l pairs alg.order n
  exact (read _).mpr ⟨ay.1,Y,cy,yr⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
