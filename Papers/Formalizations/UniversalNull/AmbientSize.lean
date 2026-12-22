import Formalizations.UniversalNull.RandomBudget
import Formalizations.UniversalNull.AmbientProduct
import Formalizations.UniversalNull.SmallCohen

/-! A uniform CH bound for the algebra of a priced relative product or a full random extension. Names need not themselves be small. -/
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
open Forest Insertion Samples BooleanZF Compression Support
open RandomInput
variable {Ψ Φ : M.Domain}

include hw in
theoremₛ product_budget {R₁ z₁ Θ : M.Domain}
    (sa : Ground.Level_d pairs w a) (left : Cba_d pairs A R z) (part : PositivePart_d M A R z C S)
    (right : Cba_d pairs A₁ R₁ z₁) (pos : PositivePart_d M A₁ R₁ z₁ Q N)
    (size : card A a) (small : card A₁ a)
    (stage : ProductStage_d pairs P W A R z C S f A₁ R₁ z₁ Q N k X T j l B H o E F Ψ h α Φ g β G)
    (price : Probability_d pairs w B H o Θ) : card B a := by
  obtain ⟨grid,_,_,_,⟨ro,big,_⟩,_⟩ := stage
  have oc := part_order Z left (fun _ h => h) part
  have oq := part_order Z right (fun _ h => h) pos
  have ia : M.IsInfiniteCardinal pairs w a :=
    ⟨sa.1.1,CantorMass.inc Z (sa.1.1.1.transitive.memberSubset sa.1.2.1)⟩
  obtainₛ D,ord := ⟪A × A₁⟫ using pairs
  refine small_regular Z hw sa (Insertion.order Z grid oc oq)
    (CantorMass.trans Z (CantorMass.inc Z ?_) (ZF.infinite_product_l pairs zf hw ia size small ord))
    ro big price
  intro x hx
  obtain_dep ⟨p,hp,r,hr,pr,_⟩ := (grid.1 _).mp hx
  exact (ord _).mpr ⟨p,((part.1 _).mp hp).1,r,((pos.1 _).mp hr).1,pr⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate AmbientSize_d / ambientSize_m () bound in M using I₀ :=
  ⟪∀ w a, Formula.satisfies_isOmega_iff(w) → Ground.level_sat_l(w,a) →
    (∀ B S z X, BooleanZF.cba_sat_l(B,S,z) → ccc_sat_l(w,B,S,z) → X ⊆ B →
      Formula.satisfies_cardinalLessOrEqual_iff(X,a) →
      ∃ H, X ⊆ H ∧ Formula.satisfies_cardinalLessOrEqual_iff(H,a) ∧ old_sat_l(B,S,z,H)) ∧
    (∀ P U L o E J c K B z A T t W C S y f H O G N k Ψ Φ σ,
      Formula.satisfies_isPowerSet_iff(P,w) → BooleanZF.cba_sat_l(U,L,o) →
      positiveCarrier_sat_l(U,L,o,E,J,c) → Formula.satisfies_cardinalLessOrEqual_iff(U,a) →
      randomStage_sat_l(w,P,E,J,c,K,B,z,A,T,t,W,C,S,y,f,H,O,G,N,k,Ψ,Φ) →
      probability_sat_l(w,H,O,z,σ) → Formula.satisfies_cardinalLessOrEqual_iff(H,a)) ∧
    (∀ P W A R z C S f A₁ R₁ z₁ Q N k X T j l B H o E F Ψ h α Φ g β G σ,
      BooleanZF.cba_sat_l(A,R,z) → positivePart_sat_l(A,R,z,C,S) →
      BooleanZF.cba_sat_l(A₁,R₁,z₁) → positivePart_sat_l(A₁,R₁,z₁,Q,N) →
      Formula.satisfies_cardinalLessOrEqual_iff(A,a) → Formula.satisfies_cardinalLessOrEqual_iff(A₁,a) →
      productStage_sat_l(P,W,A,R,z,C,S,f,A₁,R₁,z₁,Q,N,k,X,T,j,l,B,H,o,E,F,Ψ,h,α,Φ,g,β,G) →
      probability_sat_l(w,B,H,o,σ) → Formula.satisfies_cardinalLessOrEqual_iff(B,a))⟫

theoremₛ ambient_size (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    AmbientSize_d pairs := by
  intro w a hw sa
  refine ⟨fun _ _ _ _ b cc => small_closed_hull Z hw b cc sa,?_,?_⟩
  · intro P U L o E J c K B z A T t W C S y f H O G N k Ψ Φ σ py b p s st
    exact random_budget Z hw py enum onto b st p sa s
  intro P W A R z C S f A₁ R₁ z₁ Q N k X T j l B H o E F Ψ h α Φ g β G σ
  exact product_budget Z hw sa

def ambientSize : Sentence := ⟨ambientSize_m,ambientSize_m_freeClosed⟩

theoremₛ derives_ambientSize : Derives ZFC ambientSize := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (ambientSize_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (ambient_size z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
