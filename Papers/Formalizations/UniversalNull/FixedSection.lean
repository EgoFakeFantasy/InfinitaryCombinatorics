import Formalizations.UniversalNull.AdjointSection
import Formalizations.UniversalNull.Fixed

/-! The least fixed majorant is left adjoint to literal inclusion on the positive parts. -/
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

theoremₛ fixed_section (alg : BooleanZF.Cba_d pairs K L o) (act : Action_d pairs K L G E)
    (src : PositivePart_d M K L o B R) (tgt : PositivePart_d M E L o D V) :
    ∃ q I, Projection_d pairs B R D V q ∧ Section_d pairs B R D V q I ∧
      (∀ x y, ent x y q ↔ M.mem x B ∧ Ceiling_d M L E x y) ∧
      (∀ p x, ent p x I ↔ M.mem p D ∧ x = p) := by
  obtain_dep ⟨q,pq,ceiling⟩ := fixed_projection Z alg act src tgt
  have sub : M.MemberSubset D B := by
    intro p hp
    obtain ⟨pe,ne⟩ := (tgt.1 _).mp hp
    exact (src.1 _).mpr ⟨((act.2.2.2.2 _).mp pe).1,ne⟩
  obtainₛ I,fi,read := ⟪p ∈ D ↦ x ∈ B | x = p⟫ using pairs
  case bound =>
    intro p x hp eq
    exact eq.symm ▸ sub _ hp
  refine ⟨q,I,pq,⟨fi,?_,?_⟩,ceiling,read⟩
  · intro i p ip
    obtain ⟨hi,rfl⟩ := (read _ _).mp ip
    exact (ceiling _ _).mpr ⟨sub _ hi,((tgt.1 _).mp hi).1,fun _ _ => Iff.rfl⟩
  intro p i j x pi jx
  obtain ⟨hj,eq⟩ := (read _ _).mp jx
  subst x
  obtain ⟨hp,least⟩ := (ceiling _ _).mp pi
  have hi := pq.1.output_mem_of_pairMember pi
  exact (src.2 p j).trans ((and_iff_right hp).trans ((and_iff_right (sub _ hj)).trans
    ((least.2 j ((tgt.1 _).mp hj).1).symm.trans
      (((tgt.2 i j).trans ((and_iff_right hi).trans (and_iff_right hj))).symm))))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
