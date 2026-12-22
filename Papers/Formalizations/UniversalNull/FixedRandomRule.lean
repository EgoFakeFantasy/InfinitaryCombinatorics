import Formalizations.UniversalNull.FixedRefinement

/-! The invariant algebra of the full random step is precisely the full random step over the old invariant algebra. Both presentations and their common embedding live in the same ground model. -/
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
open RandomInput Prefix Support

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate FixedRandomRule_d / fixedRandomRule_m () bound in M using I₀ :=
  ⟪∀ w P A₀ L o E J c K₁ B₁ z A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁,
    Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    BooleanZF.cba_sat_l(A₀,L,o) → positivePart_sat_l(A₀,L,o,E,J) →
    randomStage_sat_l(w,P,E,J,c,K₁,B₁,z,A₁,T₁,t₁,W₁,X,R,y₁,g,H₁,O₁,G₁,N₁,l,Ψ₁,Φ₁) →
    ∃ j H, columnMap_sat_l(A₀,L,o,H₁,O₁,z,g,j) ∧ BooleanZF.cbh_sat_l(A₀,L,o,H₁,O₁,z,j) ∧
      idleFibre_sat_l(P,E,J,c,A₁,T₁,H) ∧
      ∀ G₀ U, autGroup_sat_l(A₀,L,G₀) → action_sat_l(A₀,L,G₀,U) →
      ∃ F u Q, idleGroup_sat_l(E,J,c,X,H,H₁,O₁,G₀,F,u) ∧
        Formula.satisfies_cardinalLessOrEqual_iff(F,G₀) ∧ autGroup_sat_l(H₁,O₁,F) ∧
        action_sat_l(H₁,O₁,F,Q) ∧
        (∀ a h, entry_sat_l(a,h,u) → ∀ p q i r, entry_sat_l(p,q,a) →
          entry_sat_l(p,i,j) → entry_sat_l(q,r,j) → entry_sat_l(i,r,h)) ∧
        idleGenerated_sat_l(E,U,j,H₁,O₁,z,Ψ₁,Q) ∧
        ∀ D V a₁, positivePart_sat_l(U,L,o,D,V) →
          (∀ i, i ∈ a₁ ↔ i ∈ H₁ ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(i,z)) →
          fixedRefinement_sat_l(w,P,L,U,E,J,c,D,V,X,H₁,O₁,Φ₁,Ψ₁,z,Q,a₁)⟫

theoremₛ fixed_random_rule (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    FixedRandomRule_d pairs := by
  intro w P A₀ L o E J c K₁ B₁ z A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁ hw py alg large two
  obtain_dep ⟨j,H,col,hom,idle,extend⟩ :=
    fixed_input Z enum onto w P A₀ L o E J c K₁ B₁ z A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁
      hw py alg large two
  refine ⟨j,H,col,hom,idle,?_⟩
  intro G₀ U grp act
  obtain_dep ⟨F,u,Q,group,sz,new,fixed,eq,gen⟩ := extend G₀ U grp act
  exact ⟨F,u,Q,group,sz,new,fixed,eq,gen,fun _ _ _ small hi =>
    fixed_refinement Z hw py enum onto alg act large small two col gen hi⟩

def fixedRandomRule : Sentence := ⟨fixedRandomRule_m,fixedRandomRule_m_freeClosed⟩

theoremₛ derives_fixedRandomRule : Derives ZFC fixedRandomRule := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (fixedRandomRule_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (fixed_random_rule z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
