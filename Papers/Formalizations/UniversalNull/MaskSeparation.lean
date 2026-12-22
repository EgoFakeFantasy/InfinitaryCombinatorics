import Formalizations.UniversalNull.MaskedMoment
import Formalizations.UniversalNull.WeakLimit
import Formalizations.UniversalNull.BoundedTower

/-! Equality of integrals on a generating family implies forced equality of the original prices. Different masks may use different auxiliary algebras and panels. -/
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

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate TestAlgebra_d / testAlgebra_m (B S z Q) in M using Λ :=
  ⟪Q ⊆ B ∧ stableMeets_sat_l(B,S,Q) ∧
    (∀ H, Compression.old_sat_l(B,S,z,H) → Q ⊆ H → B ⊆ H) ∧
    ∀ x, BooleanZF.bsup_sat_l(B,S,B,x) → x ∈ Q⟫

include Z hw hx hy ord reg onto hb top alg nt nc in
theoremₛ masked_uniqueness (pr : Probability_d pairs w B S z σ)
    (exh : Exhaustive_d pairs w B S z σ) (tests : TestAlgebra_d pairs B S z Q)
    (same : ∀ d, M.mem d Q → ∃ r s, MaskedMoment_d pairs w D R b B S z σ t x d r ∧
      MaskedMoment_d pairs w D R b B S z σ v y d s ∧ ValueEq_d M r s) :
    CrossPrice_d M D R b t v x y := by
  obtain_dep ⟨J,I,H,F,tr,pan,_,uf,cost⟩ := votes_for_charge Z hw alg.toBoolean_d (charge_of_price Z pr)
  obtain_dep ⟨T,tab,dt⟩ := state_digits Z ord hb top reg nt
  obtain_dep ⟨U,tab',dv⟩ := state_digits Z ord hb top reg nc
  have ta := force_digits Z ord hb top enum onto tab dt nt
  have tb := force_digits Z ord hb top enum onto tab' dv nc
  obtain_dep ⟨f,col⟩ := column_exists Z enum onto ord hw reg alg tab hx
    (state_realizations Z ord hb top reg nt dt) pan
  obtain_dep ⟨g,row⟩ := column_exists Z enum onto ord hw reg alg tab' hy
    (state_realizations Z ord hb top reg nc dv) pan
  apply cross_of_marks Z hx ord reg enum onto hb top nt nc ta tb hy
  apply cut_marks Z hw tr uf alg pan pr exh cost reg tab tab' hx hy col row
    tests.1 tests.2.1 tests.2.2.1 tests.2.2.2
  intro d hd p q cp cq
  obtain_dep ⟨r,s,left,right,eq⟩ := same d hd
  have l := moment_on_panel Z hw alg hx ord reg enum onto hb top nt ta (tests.1 d hd)
    pan col tr uf pr cost left cp
  have j := moment_on_panel Z hw alg hy ord reg enum onto hb top nc tb (tests.1 d hd)
    pan row tr uf pr cost right cq
  obtain_dep ⟨_,a,mp⟩ := cp
  obtain_dep ⟨_,a',mq⟩ := cq
  have hp := mean_real Z hw tr a.1 mp
  have hq := mean_real Z hw tr a'.1 mq
  exact eq_chain Z hw hp (real_moment Z right) hq
    (eq_chain Z hw hp (real_moment Z left) (real_moment Z right) l eq) ⟨j.2,j.1⟩

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate MaskSeparation_d / maskSeparation_m () bound in M using Λ :=
  ⟪∀ w D R b B S z σ Q A E o t C L c v x y, Formula.satisfies_isOmega_iff(w) →
    cond_order_sat_l(D,R,D) → b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,R)) →
    Forest.regular_sat_l(D,R,B,S,z) → BooleanZF.cba_sat_l(B,S,z) →
    probability_sat_l(w,B,S,z,σ) → exhaustive_sat_l(w,B,S,z,σ) → testAlgebra_sat_l(B,S,z,Q) →
    namedCharge_sat_l(w,D,R,b,A,E,o,t) → namedCharge_sat_l(w,D,R,b,C,L,c,v) → x ∈ A → y ∈ C →
    (∀ d ∈ Q, ∃ r s, maskedMoment_sat_l(w,D,R,b,B,S,z,σ,t,x,d,r) ∧
      maskedMoment_sat_l(w,D,R,b,B,S,z,σ,v,y,d,s) ∧ valueEq_sat_l(r,s)) →
    crossPrice_sat_l(D,R,b,t,v,x,y)⟫

theoremₛ mask_separation (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    MaskSeparation_d pairs := by
  intro w D R b B S z σ Q A E o t C L c v x y hw ord hb top reg alg pr exh tests nt nc hx hy same
  exact masked_uniqueness Z hw alg hx ord reg enum onto hb top nt nc hy pr exh tests same

def maskSeparation : Sentence := ⟨maskSeparation_m,maskSeparation_m_freeClosed⟩

theoremₛ derives_maskSeparation : Derives ZFC maskSeparation := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (maskSeparation_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (mask_separation z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
