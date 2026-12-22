import Formalizations.UniversalNull.PetalChain

/-! Represent an injection by a single matrix of bits. Use the entire
Cantor space on the part where the proposed set has too few reals. -/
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

variable (J₀ : kpair_convention_l.Interpretation M) in
set_predicate MixedSequence_d / mixedSequence_m (U X c k w) bound in M using J₀ :=
  ⟪∃ P F, Formula.satisfies_isPowerSet_iff(P,w) ∧ Formula.satisfies_isInjectionFromTo_iff(F,c,P) ∧
    (X ⊆ P → ¬ Formula.satisfies_cardinalLessOrEqual_iff(X,k) →
      ∀ i x, entry_sat_l(i,x,F) → x ∈ X) ∧
    ∀ i x, entry_sat_l(i,x,F) → ∀ n ∈ w, entry_sat_l(i,n,U) ↔ n ∈ x⟫

def sequenceBits : UnarySchema 4 := {
  code := closedₛ[mixedSequence_m_freeClosed] mixedSequence_m }

theoremₛ select_reals (power : pow P w) (sc : M.IsCardinalSuccessor pairs c k)
    (size : card c P) (X : M.Domain) : ∃ U, MixedSequence_d pairs U X c k w := by
  have choose : ∃ F, M.IsSetInjectionFromTo pairs F c P ∧
      (M.MemberSubset X P → ¬ card X k → ∀ i x, ent i x F → M.mem x X) := by
    by_cases good : M.MemberSubset X P ∧ ¬ card X k
    · obtain_dep ⟨F,ff,inj⟩ := contains_successor Z sc good.2
      refine ⟨F,⟨⟨ff.1,ff.2.1,?_⟩,inj⟩,fun _ _ _ _ ix => ff.output_mem_of_pairMember ix⟩
      intro i hi
      obtain_dep ⟨x,hx,ix⟩ := ff.2.2 i hi
      exact ⟨x,good.1 x hx,ix⟩
    obtain_dep ⟨F,ff⟩ := size
    exact ⟨F,ff,fun sub large => (good ⟨sub,large⟩).elim⟩
  obtain_dep ⟨F,ff,yes⟩ := choose
  obtainₛ L,un := ⟪c ∪ w⟫
  obtainₛ U,graph,read := ⟪i,n ∈ L | ∃ x, entry_sat_l(i,x,F) ∧ n ∈ x⟫ using pairs
  refine ⟨U,P,F,power,ff,yes,?_⟩
  intro i x ix n hn
  refine ⟨fun h => ?_,fun h => (read _ _).mpr ⟨(un _).mpr (.inl (ff.1.input_mem_of_pairMember ix)),
    (un _).mpr (.inr hn),x,ix,h⟩⟩
  obtain_dep ⟨_,_,y,iy,ny⟩ := (read _ _).mp h
  exact (ff.1.1.2 i y x iy ix) ▸ ny

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
