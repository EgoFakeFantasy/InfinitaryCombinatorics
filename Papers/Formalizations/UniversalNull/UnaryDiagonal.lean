import Formalizations.UniversalNull.SampleInvariant
import Formalizations.UniversalNull.JointGroup

/-! The corrected diagonal action on the objects of singleInput. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}

section
variable (L₀ : M.Models ZF)
local_alias "Q₀" => kpair_interpretation_l M (And.left L₀) (KP.exists_pair (ZF.modelsKP L₀))
set_predicate UnaryDiagonal_d / unaryDiagonal_m () bound in M using Q₀,L₀,L₀.1 :=
  ⟪∀ w P X K L a B R b A T t W C S c D V z k I E H J O ξ v Y p Q,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    system_sat_l(w,P,X,K,L,a,B,R) → cond_order_sat_l(B,R,B) → (∀ x ∈ B, entry_sat_l(x,b,R)) →
    (∀ f g, reorders_sat_l(w,P,B,R,f,g) → entry_sat_l(b,b,g)) →
    factorNames_sat_l(B,R,A,T,t) → name_pool_sat_l(B,A,t,W) → two_step_sat_l(B,R,B,b,A,T,W,C,S) →
    cond_order_sat_l(C,S,C) → c ∈ C → (∀ x ∈ C, entry_sat_l(x,c,S)) →
    regular_sat_l(C,S,D,V,z) → evaluates_sat_l(w,P,B,R,b,A,C,D,k,Q) →
    labelTable_sat_l(w,P,K,L,B,R,b,A,k,C,I) → sampleImage_sat_l(K,L,a,C,S,c,E,H,D,V,z,I,J,O,ξ,v,Y) →
    (∀ x q, entry_sat_l(x,q,p) ↔ x ∈ C ∧ ∃ s, kpair_sat_l(x,q,s)) →
    ∀ F G' r D' V' h Y', family_sat_l(w,P,X,F) → acts_sat_l(w,P,B,R,D',V',F,G',r) →
      Formula.satisfies_cardinalLessOrEqual_iff(F,w) → embedding_sat_l(C,p,D',V',z,D,V,h,Y') →
      ∃ π G ψ U, unaryBook_sat_l(w,P,F,π) ∧ jointAction_sat_l(w,P,X,π,B,R,b,A,T,C,D,V,F,G,ψ) ∧
        Formula.satisfies_cardinalLessOrEqual_iff(G,w) ∧ action_sat_l(D,V,G,U) ∧
        extendsAction_sat_l(F,r,h,G,ψ) ∧ jointEvents_sat_l(P,π,F,ψ,Q) ∧ Y ⊆ U⟫
end

theoremₛ unary_diagonal (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    UnaryDiagonal_d zf := by
  intro w P X K L a B R b A T t W C S c D V z k I E H J O ξ v Y p Q
    hw py sys ord top fixed names pool step big hc great reg values table img proj
    F G' r D' V' h Y' fam act small emb
  obtain_dep ⟨π,tapes⟩ := unary_book Z hw py sys.1 fam
  obtain_dep ⟨G,ψ,U,joint,size,action⟩ :=
    joint_group Z enum onto hw py sys ord top names pool step big reg fixed fam tapes.1
  exact ⟨π,G,ψ,U,tapes,joint,CantorMass.trans Z size small,action,
    joint_extends Z joint act emb proj,
    joint_events Z enum onto hw py ord top names pool step reg tapes.1 joint values,
    sample_invariant Z enum onto hw py ord top names pool step big reg joint hc great values.1
      table img tapes action⟩

def unaryDiagonal : Sentence := ⟨unaryDiagonal_m,unaryDiagonal_m_freeClosed⟩

theoremₛ derives_unaryDiagonal : Derives ZFC unaryDiagonal := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (unaryDiagonal_sat_l (ZFC.models_zf_l z) η).mpr (unary_diagonal z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
