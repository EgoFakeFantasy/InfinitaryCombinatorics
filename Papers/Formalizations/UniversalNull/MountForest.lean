import Formalizations.UniversalNull.PetalFork
import Formalizations.UniversalNull.VotingChart
import Formalizations.UniversalNull.SpliceVotes

/-! Interface for adjoining a forest stage to a tagged diagram. Only the relative order, labels and random rectangles enter the insertion requirement. -/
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
variable (prep : Prepared pairs w a B R D S)
    (sk : Ground.Level_d pairs a k) (sc : M.IsCardinalSuccessor pairs c k)
open Forest RandomInput
variable (cat : Catalogue pairs a k c B D F L U)
    (hb : M.mem b B) (top : ∀ p, M.mem p B → ent p b R)
    (bk : Book_d M w P T) (hr : M.mem r w) (sr : M.SuccessorOf r j) (ij : M.mem o j)
    (low : ∀ i, M.mem i c → ∀ n, M.mem n w → Lower_d M B R B (fun p => RowBit_d M H i n p))
open Insertion
variable {Φ Ψ Λ : M.Domain}

def Mounts (w P B R D S F L U δ s v G b d : M.Domain) : Prop :=
  ∀ d₀ t q, M.mem d₀ D → ent s d₀ S → M.mem t D → ent t d₀ S →
    EarlierCopy_d M L U s t δ q → ∀ V, (∀ x y, ent x y V ↔ M.mem x v ∧ M.mem y v ∧ ent x y R) →
    ∀ ov : Cond_order_d M v V v, ∀ A E z Y C K x f,
      Name_d M v A → Name_d M v E → Name_d M v z → ForestValues Z w s G R b v V d A E z ov →
      Forces_d M v V v (preord_m .newest (.bound 1)) (ord_env_l M A E) d →
      Two_step_d M v V v d A E Y C K → Cond_order_d M C K C → Name_pool_d M v A z Y →
      KPair_d M x d z → M.mem x C → (∀ y, M.mem y C → ent y x K) →
      Projection_d pairs C K v V f → (∀ y p, ent y p f ↔ M.mem y C ∧ ∃ r, KPair_d M y p r) →
      ∃ e J Φ l, M.mem e D ∧ ent e d₀ S ∧
        (∀ x y, ent x y J ↔ M.mem x e ∧ M.mem y e ∧ ent x y R) ∧ OpensOn_d M C K e J Φ ∧
        M.mem l w ∧ ∀ W, fn W C e →
          (∀ p y, ent p y W ↔ M.mem p C ∧ ∃ X, ent y X Φ ∧ Rpr_d C K C p X) →
          ∀ μ, MarkRelation_d M v V d l P s C W e J μ →
            Splices pairs w P B R D S F L U μ δ s e J l

def Assembles (w P c B R D S F L U : M.Domain) : Prop :=
  ∀ s t δ q, M.mem s D → M.mem t D → M.mem δ c → EarlierCopy_d M L U s t δ q →
    ∃ u v I G b d, M.mem u D ∧ M.mem v D ∧ ent u s S ∧ ent u t S ∧
      TwinProjection_d pairs s t u v R I G ∧ SerialCopy_d M s R I F ∧
      Cond_order_d M s R s ∧ M.mem b s ∧ (∀ p, M.mem p s → ent p b R) ∧
      M.mem d v ∧ ent b d G ∧ (∀ p, M.mem p v → ent p d R) ∧
      (Fork_d M s v R G → Mounts Z w P B R D S F L U δ s v G b d)

theoremₛ Assembles.combines (diagram : Assembles Z w P c B R D S F L U) :
    Combines pairs c D R S F L U := by
  intro s t δ q hs ht dc earlier
  obtain_dep ⟨u,v,I,G,_,_,hu,hv,us,ut,tw,serial,_⟩ := diagram _ _ _ _ hs ht dc earlier
  exact ⟨u,v,I,G,hu,hv,us,ut,tw,serial⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
