import Formalizations.UniversalNull.FastTransport
import Formalizations.UniversalNull.StageSplice
import Formalizations.UniversalNull.AnswerPull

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
variable {Φ Ψ Λ Φ' Ψ' Λ' Z₀ Z₁ : M.Domain}
variable (represented : ∀ x, M.mem x d → ∃ y, M.mem y X ∧
    ∀ p P, M.mem p f → ent p P Φ → (ent p x R ↔ ent P y V))
variable (iso : M.IsSetBijectionFromTo pairs Φ f A)
    (le : ∀ p q P Q, ent p P Φ → ent q Q Φ → (ent p q R ↔ ent P Q V))
variable {F₀ F₁ F₂ C₀ C₁ C₂ : M.Domain}

include represented iso le in
theoremₛ fast_arrival (initial : M.IsSetBijectionFromTo pairs Ψ e E)
    (agree : ShowsBelow_d M R V Φ Ψ F)
    (carry : KeepsFast_d M w E T Y A V X F) (pull : Pulled_d M Ψ C K)
    (fast : Fast_d M w E E Y T K) : Fast_d M w f e d R C := by
  obtain_dep ⟨J,sent⟩ := send_answers Z E A F K
  apply fast_across Z represented iso le (carry K J sent fast)
  rintro n i p P pP ⟨Q,hQ,pq,ans⟩
  obtain_dep ⟨U,hU,uq,un⟩ := (sent _ hQ _ _).mp ans
  obtain_dep ⟨q,hq,qU⟩ := initial.2 _ hU
  exact ⟨q,hq,(agree _ _ _ qU uq _ _ pP).mpr pq,(pull _ _ qU _ _).mpr un⟩

include Z in
theoremₛ tagged_positives (tag : TaggedTop_d pairs f R A V z Φ)
    (pos : ∀ x, M.mem x E ↔ M.mem x A ∧ x ≠ z) :
    M.IsSetBijectionFromTo pairs Φ f E := by
  refine ⟨⟨⟨tag.1.1.1,tag.1.1.2.1,?_⟩,tag.1.2⟩,?_⟩
  · intro p hp
    obtain_dep ⟨x,hx,px⟩ := tag.1.1.2.2 p hp
    exact ⟨x,(pos _).mpr ⟨hx,tag.2.1 _ _ px⟩,px⟩
  intro x hx
  obtain_dep ⟨p,px⟩ := tag.2.2.1 _ ((pos _).mp hx).1 ((pos _).mp hx).2
  exact ⟨p,tag.1.1.input_mem_of_pairMember px,px⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
