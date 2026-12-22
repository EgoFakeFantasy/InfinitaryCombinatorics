import Formalizations.UniversalNull.AppendMark
import Formalizations.UniversalNull.SmallCohen
import Formalizations.UniversalNull.FastArrival

/-! One construction supplies the Cohen cut, its fixed algebra, extension of probabilities and an ordinal placement above an arbitrary bound. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate CohenAppend_d / cohenAppend_m () bound in M using I₀ :=
  ⟪∀ w a k c u Γ Λ T, Formula.satisfies_isOmega_iff(w) → Ground.level_sat_l(w,a) →
    Formula.satisfies_isCardinalSuccessor_iff(k,a) → Formula.satisfies_isCardinalSuccessor_iff(c,k) →
    (∀ x, ¬ x ∈ u) → h_sat_l(k,Γ) → Formula.satisfies_cardinalLessOrEqual_iff(T,w) → (∃ x, x ∈ T) →
    ∀ i d X θ r E v h W I Q K L o f σ, placed_sat_l(c,u,Λ,i,d,X,θ,r,E,v,h,W) →
      printable_sat_l(w,a,k,θ,E,v,h) → fitsMarks_sat_l(u,θ,E,v,h,I,Q) →
      BooleanZF.cba_sat_l(K,L,o) → taggedTop_sat_l(E,v,K,L,o,f) → probability_sat_l(w,K,L,o,σ) →
      ∀ α ∈ c, ∃ A R z Y G F e b τ, cohenVertex_sat_l(w,T,K,L,o,A,R,z,Y,G,F,e,b) ∧
        Formula.satisfies_cardinalLessOrEqual_iff(A,a) ∧ extendsPrices_sat_l(w,K,L,o,A,R,z,F) ∧
        probability_sat_l(w,A,R,z,τ) ∧ marginal_sat_l(F,σ,τ) ∧
        appendsMark_sat_l(w,a,k,c,u,Γ,X,θ,r,h,f,I,Q,α,A,R,z,F)⟫

theoremₛ cohen_append (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    CohenAppend_d pairs := by
  intro w a k c u Γ Λ T hw sa sk sc empty layer st ne i d X θ r E v h W I Q K L o f σ
    src ok fits base num price α ac
  have ia : M.IsInfiniteCardinal pairs w a :=
    ⟨sa.1.1,inc Z (sa.1.1.1.transitive.memberSubset sa.1.2.1)⟩
  have wk := sk.1.1.transitive _ sk.2.1 _ sa.1.2.1
  obtain_dep ⟨D,V,part⟩ := positive_part Z K L o
  have bj := tagged_positives Z num part.1
  obtainₛ g,inv,_rev := ⟪invₛ(f)⟫ via bj
  have small := CantorMass.trans Z (show card D E from ⟨g,inv.1⟩) (inc Z ok.2.1)
  obtain_dep ⟨p,hp,_⟩ := ok.2.2.1
  obtain_dep ⟨x,hx,_⟩ := bj.1.1.2.2 _ hp
  obtain_dep ⟨A,R,z,Y,G,F,e,b,τ,vertex,size,live,extend,pt,agree⟩ :=
    small_cohen Z hw base part enum onto sa hx small st ne price
  exact ⟨A,R,z,Y,G,F,e,b,τ,vertex,size,extend,pt,agree,
    append_mark Z hw sk src ok num vertex.2.1 vertex.2.2.1 ia sc wk layer empty fits base
      ac vertex.1 size live pt⟩

def cohenAppend : Sentence := ⟨cohenAppend_m,cohenAppend_m_freeClosed⟩

theoremₛ derives_cohenAppend : Derives ZFC cohenAppend := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (cohenAppend_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 η).mpr (cohen_append z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
