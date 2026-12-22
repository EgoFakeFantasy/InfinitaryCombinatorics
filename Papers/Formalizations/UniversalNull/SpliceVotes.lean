import Formalizations.UniversalNull.ReservoirReplay
import Formalizations.UniversalNull.LabelOverlap
import Formalizations.UniversalNull.InsertedMap

/-! The insertion property quantifies over petal conditions and labels alone. It is independent of the matrix of point names and of the eventual test. -/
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

def SpliceAt (I₀ : kpair_convention_l.Interpretation M)
    (w P B R D S F μ s t e J l d : M.Domain) : Prop :=
  ∃ I, M.IsSetBijectionFromTo I₀ I s t ∧ SerialCopy_d M s R I F ∧
  ∃ u V p A E z C K N G, M.mem u D ∧ ent u e S ∧ ent u t S ∧
    (∀ x y, ent x y V ↔ M.mem x d ∧ M.mem y d ∧ ent x y R) ∧
    (∀ q, M.mem q d → ent q p V) ∧ FactorNames_d M d V A E z ∧ Two_step_d M d V d p A E N C K ∧
    Cond_order_d M C K C ∧ Check_d M p w G ∧
    ∃ W, Reg_map_d M C K C u R B W ∧
      (∀ x y z, ent x y W → ent x z W → y = z) ∧
      (∀ x y q r, ent x y W → KPair_d M x q r → ent y q R) ∧
      LabelOverlap_d I₀ w P μ s I R u e J l d V p A G C W

def Splices (I₀ : kpair_convention_l.Interpretation M)
    (w P B R D S F L U μ δ s e J l : M.Domain) : Prop :=
  ∀ d, M.mem d D → ent d e S → ∀ X, ent d X U →
    ∀ q t, M.mem t D → (∀ x, M.mem x X → M.mem x δ → M.mem x q) →
      EarlierCopy_d M L U s t δ q → SpliceAt I₀ w P B R D S F μ s t e J l d

include py prep low in
theoremₛ splice_votes (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (dc : M.mem δ c) (hs : M.mem s D) (os : Cond_order_d M s R s)
    (oe : Cond_order_d M e J e) (vote : VotingName Z e J w P μ H δ s h oe)
    (coh : CoherentAt M e J μ P s R)
    (splices : Splices pairs w P B R D S F L U μ δ s e J l) :
    AcceptsCopies pairs w P B R D S F L U H δ s e J h l := by
  intro d hd de X dx q i t _ ht fresh earlier same
  obtain_dep ⟨I,copy,serial,u,V,p,A,E,z,C,K,N,G,hu,ue,ut,rel,hp,fnames,step,dst,check,
    W,reg,unique,proj,meet⟩ := splices _ hd de _ dx _ _ ht fresh earlier
  refine ⟨u,V,p,A,E,z,C,K,N,G,hu,ue,ut,rel,hp,fnames,step,dst,check,W,reg,unique,proj,?_⟩
  apply votes_track Z py oe vote os coh _ enum onto same copy serial meet
  intro p q hp hq pq n hn
  have pos := prep.sys.inside _ hs _ hp
  exact low _ dc _ hn q p (prep.sys.inside _ hs _ hq).1 ⟨pos.1,pos.2,pq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
