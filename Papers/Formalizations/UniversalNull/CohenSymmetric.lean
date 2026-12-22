import Formalizations.UniversalNull.RightFixed
import Formalizations.UniversalNull.CohenCut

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
open Support

variable (J₀ : kpair_convention_l.Interpretation M) in
set_predicate CohenSymmetric_d / cohenSymmetric_m () bound in M using J₀ :=
  ⟪∀ w T D V, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_cardinalLessOrEqual_iff(T,w) →
    (∃ c, c ∈ T) → cond_order_sat_l(D,V,D) → (∃ b, b ∈ D) →
    ∃ Y F J C S f g A R z B U e d L G,
      Formula.satisfies_isCartesianProduct_iff(Y,T,w) ∧
      (∀ p, p ∈ F ↔ fn_sat_l(w,w,Y,p)) ∧ Formula.satisfies_cardinalLessOrEqual_iff(F,w) ∧
      (∀ p q, entry_sat_l(p,q,J) ↔ p ∈ F ∧ q ∈ F ∧ q ⊆ p) ∧
      cond_order_sat_l(F,J,F) ∧ ordinaryAlgebra_sat_l(D,V,F,J,C,S,f,g,A,R,z,B,U) ∧
      (∀ x, x ∈ e ↔ x ∈ A ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z)) ∧
      (∀ x, x ∈ d ↔ x ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,z)) ∧
      cohenGrid_sat_l(e,d,R,F,L) ∧
      Formula.satisfies_cardinalLessOrEqual_iff(G,w) ∧ autGroup_sat_l(A,R,G) ∧ action_sat_l(A,R,G,B) ∧
      (∃ N, total_sat_l(w,e,R,N) ∧ fast_sat_l(w,e,e,d,R,N)) ∧
      ∀ H, ∃ W, paid_sat_l(w,T,e,R,W) ∧ ∀ α, ∃ K,
        earns_sat_l(w,T,d,e,R,H,W,α,K) ∧ fast_sat_l(w,e,e,d,R,K)⟫


theoremₛ cohen_symmetric : CohenSymmetric_d pairs := by
  intro w T D V hw st ne oD nd
  obtain_dep ⟨Y,F,J,C,S,f,g,A,R,z,B,U,e,d,L,alphabet,strings,small,ext,oF,ordinary,
    top,low,grid,fast,marks⟩ := cohen_cut Z w T D V hw st ne oD nd
  obtain ⟨pr,ordC,_,_,co,big,_,fst,_,_⟩ := (show OrdinaryAlgebra_d pairs D V F J C S f g A R z B U from ordinary)
  obtain_dep ⟨_,_,_,_,_,bx⟩ := fst
  have left : Image_d M A f B := bx.2.2.2.2.1
  obtain_dep ⟨G,sg,grp,act⟩ := right_fixed Z hw pr ordC co big left small
    (fun _ hp _ hq => move_compatible Z hw strings ext hp hq)
  exact ⟨Y,F,J,C,S,f,g,A,R,z,B,U,e,d,L,G,alphabet,strings,small,ext,oF,ordinary,
    top,low,grid,sg,grp,act,fast,marks⟩

def cohenSymmetric : Sentence := ⟨cohenSymmetric_m,cohenSymmetric_m_freeClosed⟩

theoremₛ derives_cohenSymmetric : Derives ZFC cohenSymmetric := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (cohenSymmetric_sat_l (pairing z) z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (cohen_symmetric z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
