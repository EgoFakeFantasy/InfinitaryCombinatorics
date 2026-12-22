import Formalizations.UniversalNull.BoxMotion
import Formalizations.UniversalNull.MoveSide
import Formalizations.UniversalNull.JointMotion

/-! Moving a box by a single member of the actual joint group transports
the forcing decision and the full forest condition simultaneously. -/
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
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : pow P w) (sys : System_d pairs w P X K L a B R)
    (ord : Cond_order_d M B R B) (top : ∀ p, M.mem p B → ent p b R)
    (names : FactorNames_d M B R A T t) (pool : Name_pool_d M B A t W)
    (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (fam : Family_d pairs w P X F)
    (labels : Cond_order_d M K L K) (great : ∀ t, M.mem t K → ent t a L)
variable {τ : M.Domain}
    (fe : fin E) (index : TapeIndex_d M w E J)
    (single : UnaryBook_d pairs w P F π) (many : TensorBook_d pairs w P E J F π τ)
    (group : JointAction_d pairs w P X τ B R b A T C D V F G ψ)
    (hy : M.mem Y D) (inv : ∀ h, M.mem h G → ent Y Y h)
local_alias "lab" => Forest.Label_d M
variable {Φ : M.Domain → M.Domain → M.Domain → Prop}
    (cover : ∀ c, M.mem c E → ∃ A B, Φ c A B)
    (pass : ∀ c A B, Φ c A B → M.mem c E ∧ CellPass_d pairs w P f A B)
    (src : ∀ u, M.mem u I ↔ M.mem u P ∧ ∀ c A B, Φ c A B → TrackIn_d M w P J c u A)
    (dst : ∀ u, M.mem u U ↔ M.mem u P ∧ ∀ c A B, Φ c A B → TrackIn_d M w P J c u B)

include enum onto hw py ord top names pool step reg fe index single many group hy inv cover pass src dst in
theoremₛ box_side (hf : M.mem f F) (cu : Clopen_d M w P U) (hp : M.mem p B)
    (side : ForceSide_d M B R b w Y U p i) :
    ∃ q, M.mem q B ∧ Reindexed_d M w P f p q ∧ ForceSide_d M B R b w Y I q i := by
  obtain_dep ⟨h,hh,fh⟩ := group.1.2.2 f hf
  obtain_dep ⟨_,N,_,g,u,j,H,fp,reord,fix,fu,cf,named,diag⟩ := (group.2.2 f h).mp fh
  obtain_dep ⟨l,fl,ten⟩ := many.2 f u fu
  obtain_dep ⟨_,r,one⟩ := single.1.2.1 f l fl
  obtain_dep ⟨_,v,all⟩ := many.1.2.1 f u fu
  obtain ⟨pre,forward,back⟩ := box_motion Z hw py fe index cover pass src dst
    fp (single.2 f l fl) one.1 ten all.1
  obtain_dep ⟨q,pq⟩ := reord.1.total p hp
  obtain ⟨_,hq,move⟩ := (reord.2 p q).mp pq
  exact ⟨q,hq,move,side_moves Z enum onto hw py ord top names pool step reg reord.1 fix
    all cf named cu pre forward back hy ((diag.2.2 Y Y).mp (inv h hh)).2.2 pq side⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
