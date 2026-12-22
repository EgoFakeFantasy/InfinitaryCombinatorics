import Formalizations.UniversalNull.OrbitLift
import Formalizations.UniversalNull.ColumnHom
import Formalizations.UniversalNull.RandomSpeed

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
open Forest RandomInput Insertion
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable {z₀ : M.Domain}
    (part : PositivePart_d M K L z₀ B R)
    (rd : TopReading_d pairs B R C D V z I J Φ)
    (inj : M.IsSetInjective pairs Φ) (same : ∀ p, M.mem p B → ∀ X, ent p X j ↔ ent p X Φ)

    (hom : BooleanZF.Cbh_d pairs K L z₀ D V z j)
    (pos : ∀ x, M.mem x d ↔ M.mem x D ∧ x ≠ z)
open Support Guardrail.Prediction

include part rd inj same hom pos in
theoremₛ random_null (act : Action_d pairs K L G E)
    (mark : RandomMark_d pairs w B R b C H D V K L z₀ j I J Φ G E) :
    ∃ F Q, card F G ∧ AutGroup_d M D V F ∧ Action_d pairs D V F Q ∧
      OrbitMap_d pairs G F j ∧
      ∀ X Y, (∀ x, M.mem x X ↔ M.mem x E ∧ x ≠ z₀) →
        (∀ y, M.mem y Y ↔ M.mem y Q ∧ y ≠ z) → KeepsFast_d M w B L X d V Y j := by
  obtain_dep ⟨F,Ψ,Q,U,idle,size,grp,big,comm,_,cut,_,keep⟩ := mark
  refine ⟨F,Q,size,grp,big,orbit_map_of_lift Z hom act big idle.1 idle.2.1 comm,?_⟩
  intro X Y src dst
  have sub : M.MemberSubset X B := by
    intro x hx
    obtain ⟨xe,nx⟩ := (src _).mp hx
    exact (part.1 _).mpr ⟨((act.2.2.2.2 x).mp xe).1,nx⟩
  have fixed y : M.mem y Y ↔ M.mem y d ∧ M.mem y Q := by
    refine (dst _).trans ⟨fun ⟨yq,ne⟩ => ⟨(pos _).mpr ⟨((big.2.2.2.2 y).mp yq).1,ne⟩,yq⟩,?_⟩
    exact fun ⟨yd,yq⟩ => ⟨yq,((pos _).mp yd).2⟩
  exact random_speed Z part rd inj same pos sub cut fixed
    (fun N => keep B X N (fun _ h => h) sub (fun x _ xe nx => (src x).mpr ⟨xe,nx⟩))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
