import Formalizations.UniversalNull.CompleteTags
import Formalizations.UniversalNull.PrintTop
import Formalizations.UniversalNull.HereditaryCodes

/-! One internal injection of H(k) into k works for every small endpoint, every permitted payload and every partial naming. The same injection is used before and after every insertion. -/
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
variable (ia : M.IsInfiniteCardinal pairs w a)
    (sc : M.IsCardinalSuccessor pairs c k) (sub : M.MemberSubset X c)
    (xs : card X a) (small : card A a)
open Forest RandomInput Insertion Samples

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate Reindexed_d / reindexed_m (w a k c H W X N A T z) in M using I₀ :=
  ⟪∃ Y G d θ r E v h f, Y ⊆ c ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y,a) ∧
    highExtension_sat_l(X,N,Y,G) ∧ namesTop_sat_l(Y,A,z,G) ∧ d ∈ H ∧
    template_sat_l(d,θ,E,v,h,W) ∧ or_subset_rank_sat_l(Y,θ,r) ∧
    printable_sat_l(w,a,k,θ,E,v,h) ∧ taggedTop_sat_l(E,v,A,T,z,f) ∧
    ∀ α x, tagValue_sat_l(r,h,f,α,x) ↔ entry_sat_l(α,x,G)⟫

set_predicate PrintExtensions_d / printExtensions_m () bound in M using I₀ :=
  ⟪∀ w a k c, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isCardinalSuccessor_iff(a,w) →
    Ground.level_sat_l(a,k) → Formula.satisfies_isCardinalSuccessor_iff(c,k) →
    ∃ H Λ, h_sat_l(k,H) ∧ Formula.satisfies_isInjectionFromTo_iff(Λ,H,k) ∧
      ∀ W ∈ H, ∀ X N A T z σ, X ⊆ c → Formula.satisfies_cardinalLessOrEqual_iff(X,a) →
        partialTags_sat_l(X,A,z,N) → Formula.satisfies_cardinalLessOrEqual_iff(A,a) →
        BooleanZF.cba_sat_l(A,T,z) → (∃ x ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,z)) →
        probability_sat_l(w,A,T,z,σ) → Reindexed_d(w,a,k,c,H,W,X,N,A,T,z)⟫
end

include hw sk ia sc sub xs small in
theoremₛ reindex_top (layer : H_d pairs k H) (wk : M.mem w k) (wh : M.mem W H)
    (part : PartialTags_d M X A z N) (alg : BooleanZF.Cba_d pairs A T z)
    (live : ∃ x, M.mem x A ∧ x ≠ z) (pf : Probability_d pairs w A T z σ) :
    Reindexed_d pairs w a k c H W X N A T z := by
  obtain_dep ⟨Y,G,yc,ys,high,names⟩ := complete_tags Z hw sk ia sc sub xs small part
  obtain_dep ⟨θ,r,hθ,rk⟩ := support_rank Z sc.1.1 sk yc ys
  have reg := ZFC.cardinal_succ_regular_l pairs Z hw ia sk
  obtain_dep ⟨d,E,v,h,f,dh,tp,ok,num,read⟩ := print_top Z hw rk names reg wk sk.2.1 layer hθ wh
    small alg live pf
  exact ⟨Y,G,d,θ,r,E,v,h,f,yc,ys,high,names,dh,tp,rk,ok,num,read⟩

theoremₛ print_extensions : PrintExtensions_d pairs := by
  intro w a k c hw sa sk sc
  have ia : M.IsInfiniteCardinal pairs w a := ⟨sa.1,inc Z (sa.1.1.transitive.memberSubset sa.2.1)⟩
  have wk := sk.1.1.1.transitive _ sk.1.2.1 _ sa.2.1
  obtain_dep ⟨H,layer⟩ := ZF.h_exists_l pairs zf sk.1.1
  obtain_dep ⟨Λ,col⟩ := hereditary_codes Z hw ia sk layer
  refine ⟨H,Λ,layer,col,?_⟩
  intro W wh X N A T z σ sub xs part small alg live pf
  exact reindex_top Z hw sk.1 ia sc sub xs small layer wk wh part alg live pf

def printExtensions : Sentence := ⟨printExtensions_m,printExtensions_m_freeClosed⟩

theoremₛ derives_printExtensions : Derives ZFC printExtensions := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (printExtensions_sat_l (kpair_interpretation_l N z.1
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))) z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
      (print_extensions z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
