import Formalizations.UniversalNull.RowReservoir
import Formalizations.UniversalNull.ReplayAt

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

def InsertedAt (I₀ : kpair_convention_l.Interpretation M)
    (w P B R D S H i t e J h l d : M.Domain) : Prop :=
  ∃ u V p A E z C K N G, M.mem u D ∧ ent u e S ∧ ent u t S ∧
    (∀ x y, ent x y V ↔ M.mem x d ∧ M.mem y d ∧ ent x y R) ∧
    (∀ q, M.mem q d → ent q p V) ∧ FactorNames_d M d V A E z ∧ Two_step_d M d V d p A E N C K ∧
    Cond_order_d M C K C ∧ Check_d M p w G ∧
    ∃ W, Reg_map_d M C K C u R B W ∧
      (∀ x y z, ent x y W → ent x z W → y = z) ∧
      (∀ x y q r, ent x y W → KPair_d M x q r → ent y q R) ∧
      Tracks_d I₀ w P H i t R u e J h l d V p A G C W

def AcceptsCopies (I₀ : kpair_convention_l.Interpretation M)
    (w P B R D S F L U H δ s e J h l : M.Domain) : Prop :=
  ∀ d, M.mem d D → ent d e S → ∀ X, ent d X U →
    ∀ q i t, M.mem i δ → M.mem t D → (∀ x, M.mem x X → M.mem x δ → M.mem x q) →
      EarlierCopy_d M L U s t δ q → SameRow_d M w F H δ s i t →
      InsertedAt I₀ w P B R D S H i t e J h l d

include py prep cat sc hb top bk hr sr ij low in
theoremₛ reservoir_replay (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (dc : M.mem δ c) (copies : CopiesBelow pairs a w B R D S F L U H d₀ δ s)
    (he : M.mem e D) (rel : ∀ x y, ent x y J ↔ M.mem x e ∧ M.mem y e ∧ ent x y R)
    (chart : LocalChart Z e J w h (prep.sys.restricted_order Z he rel))
    (key : M.mem l w) (insert : AcceptsCopies pairs w P B R D S F L U H δ s e J h l) :
    ∃ f, SamplerName Z B R b e f w prep.sys.order ∧ Replay Z pairs B R D S b e H δ f w T j := by
  obtain_dep ⟨f,samp,cont⟩ := continue_sampler Z prep.sys he rel prep.omega hb chart
  refine ⟨f,samp,?_⟩
  intro d hd de Γ γ Y flags
  obtain_dep ⟨_,_,fu⟩ := cat.supports
  obtain_dep ⟨X,_,dx⟩ := fu.2.2 d hd
  obtainₛ A,cut := ⟪x ∈ X | x ∈ δ⟫
  have small := CantorMass.trans Z (inc Z (show M.MemberSubset A X from
    fun x hx => ((cut _).mp hx).1)) (cat.small _ _ dx)
  obtain_dep ⟨q,i,t,aq,id,ht,_,early,rd,same⟩ := copies A (fun _ h => ((cut _).mp h).2) small
  obtain_dep ⟨u,V,p,A',E,z,C,K,N,G,hu,ue,ut,atD,high,names,step,dst,ck,W,reg,one,proj,tracks⟩ :=
    insert d hd de X dx q i t id ht (fun x hx xd => aq _ ((cut _).mpr ⟨hx,xd⟩)) early same
  exact replay_at Z py prep he rel chart cont hb top samp.1 key bk hr sr ij
    (fun i hi => low _ (sc.1.1.transitive _ dc _ hi)) enum onto hd atD id ht rd hu ue ut high
    names step dst ck reg one proj tracks γ flags

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
