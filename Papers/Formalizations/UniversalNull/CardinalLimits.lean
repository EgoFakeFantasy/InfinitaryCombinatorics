import Formalizations.UniversalNull.LimitProbability
import Formalizations.UniversalNull.ThreadSize
import Formalizations.UniversalNull.DirectLimits
import Formalizations.UniversalNull.CompletedRates

/-! Apply the path with lower endpoint two to obtain both the strictly positive probability and the size bound on the same completed algebra. -/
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
open Forest Insertion Samples
variable {θ θ₀ θ₁ u₂ v₀ v₁ v₂ f₀ f₁ F₀ F₁ D₀ D₁ O₀ O₁ R₀ R₁ S₀ S₁ : M.Domain}
variable {Δ Γ Λ Φ Ψ Ξ Θ z₀ z₁ : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate CardinalLimits_d / cardinalLimits_m () bound in M using I₀ :=
  ⟪∀ w a, Formula.satisfies_isOmega_iff(w) → Ground.level_sat_l(w,a) →
    (∀ B S z E f, BooleanZF.cba_sat_l(B,S,z) → probability_sat_l(w,B,S,z,f) →
      E ⊆ B → (∀ x ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z) → ∃ y ∈ E, ¬ Formula.satisfies_extensionalEq_iff_eq(y,z) ∧ entry_sat_l(y,x,S)) →
      Formula.satisfies_cardinalLessOrEqual_iff(E,a) → Formula.satisfies_cardinalLessOrEqual_iff(B,a)) ∧
    ∀ θ E A B G F H X R K V z U T Φ, verticalChain_sat_l(θ,E,A,B,G,F) →
      booleanLimit_sat_l(θ,E,A,X,R,K,V,z,U,T,Φ) →
      continuousPrices_sat_l(w,θ,E,A,B,G,F,H) → (∀ j ∈ θ, ∃ i ∈ θ, j ∈ i) →
      (∀ i ∈ θ, ∀ D V, orderAt_sat_l(B,i,D,V) → ∀ p ∈ D, ∀ q ∈ D,
        ∃ r ∈ D, entry_sat_l(r,p,V) ∧ entry_sat_l(r,q,V)) →
      (∃ i ∈ θ, ∃ D V b C S f, stackEntry_sat_l(E,B,F,H,i,D,V,b,C,S,f) ∧ fa_sat_l(w,D,V,b,C,S,f)) →
      Formula.satisfies_cardinalLessOrEqual_iff(θ,a) →
      (∀ i ∈ θ, ∀ D V, orderAt_sat_l(E,i,D,V) → Formula.satisfies_cardinalLessOrEqual_iff(D,a)) →
      (∃ f, probability_sat_l(w,K,V,z,f)) ∧ Formula.satisfies_cardinalLessOrEqual_iff(K,a)⟫

theoremₛ cardinal_limits (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    CardinalLimits_d pairs := by
  intro w a hw sa
  constructor
  · intro B S z E f alg pf sub dense se
    exact small_completion Z hw alg sub dense (probability_ccc Z hw alg pf) sa se
  rintro θ E A B G F H X R K V z U T Φ ⟨line,baseLine,maps,proj⟩ ⟨high,stage,_⟩
    ⟨tops,issued,crown,steps,cont⟩ lim dir ⟨i,hi,D,V',b,C,S,f,d,fa⟩ st small
  obtain_dep ⟨Y,N,low⟩ := thread_limit Z baseLine
  obtain_dep ⟨h,m⟩ := make_thread_map Z line baseLine high.1 low.1 maps
  have price := priced_limit Z hw line baseLine maps tops issued crown proj steps cont high low m dir
    enum onto lim hi d fa
  have ia : M.IsInfiniteCardinal pairs w a :=
    ⟨sa.1.1,CantorMass.inc Z (sa.1.1.1.transitive.memberSubset sa.1.2.1)⟩
  have bound := small_threads Z hw line high ia st small
  exact ⟨open_part_probability Z high.2.2 stage price,small_open_part Z hw sa bound stage price⟩

def cardinalLimits : Sentence := ⟨cardinalLimits_m,cardinalLimits_m_freeClosed⟩

theoremₛ derives_cardinalLimits : Derives ZFC cardinalLimits := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (cardinalLimits_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (cardinal_limits z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
