import Formalizations.UniversalNull.TwinReading
import Formalizations.UniversalNull.VoteWindow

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
variable (ord : Cond_order_d M v L v) (step : Two_step_d M v L v d A T U C K)
    (dst : Cond_order_d M C K C) (nt : Name_d M v T)

    (dense : Dmap_d C K C e J e W) (oe : Cond_order_d M e J e)
    (pre : Forces_d M v L v (preord_m (.bound 0) (.bound 1)) (ord_env_l M A T) d)
    (mark : MarkRelation_d M v L d k P s C W e J μ)
    {Δ : M.Domain → Prop} (gen : Generic_d M e J e Δ)
local_alias "pulled" => Pull_generic_d M W Δ
local_alias "first" => First_generic_d M v L pulled
local_alias "Base" => extension_l M zf v L v first
local_alias "Stage" => extension_l M zf e J e Δ
local_alias "second" => Second_generic_d M zf v L v first pulled
variable (values : ForestValues Z w s G R b v L d A T t₀ ord)
    (nh : Name_d M v t₀) (hk : M.mem k w)
    (prep : Prepared pairs w a B R D S) (hv : M.mem v D)
    (rel : ∀ x y, ent x y L ↔ M.mem x v ∧ M.mem y v ∧ ent x y R)
    (hs : M.mem s D) (ht : M.mem t D) (hu : M.mem u D)
    (us : ent u s S) (ut : ent u t S)
    (tw : TwinProjection_d pairs s t u v R F G)
    (low : ∀ i, M.mem i c → ∀ n, M.mem n w → Lower_d M B R B (fun p => RowBit_d M H i n p))
    (diff : MatrixApart_d M w c B R H) (hi : M.mem δ c) (hj : M.mem i c) (ne : δ ≠ i)
    (ri : ReadsIndex_d M w B R H s δ) (rj : ReadsIndex_d M w B R H t i)
    (copy : ∀ a b, ent a b F → ∀ n, M.mem n w → (RowBit_d M H δ n a ↔ RowBit_d M H i n b))
include py ord step dst nt dense oe pre mark values nh hk prep hv rel hs ht hu us ut tw low diff hi hj ne ri rj copy

theoremₛ voting_chart (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hr : M.mem r e) (top : ∀ q, M.mem q e → ent q r J) :
    CoherentAt M e J μ P s R ∧ ∃ h, VotingName Z e J w P μ H δ s h oe := by
  constructor
  · intro Ω γ
    obtain_dep ⟨p,gp⟩ := γ.inhabited
    obtain_dep ⟨j,checks,_⟩ := check_map_l oe zf γ gp
    exact (twin_reading Z py ord step dst nt dense oe pre mark γ values nh hk prep hv rel hs ht hu
      us ut tw low diff hi hj ne ri rj copy enum onto gp j checks).2
  apply voting_name Z oe hr top
  intro Ω γ gr j chk _ _
  exact (twin_reading Z py ord step dst nt dense oe pre mark γ values nh hk prep hv rel hs ht hu
    us ut tw low diff hi hj ne ri rj copy enum onto gr j chk).1

omit py ord step dst nt dense oe pre mark values nh hk prep hv rel hs ht hu us ut tw low diff hi hj ne ri rj copy in
include Z in
theoremₛ principal_top {Φ : M.Domain} (code : OpensOn_d M C K e J Φ)
    (fw : fn W C e)
    (rule : ∀ p y, ent p y W ↔ M.mem p C ∧ ∃ X, ent y X Φ ∧ Rpr_d C K C p X)
    (hx : M.mem x C) (top : ∀ p, M.mem p C → ent p x K) :
    ∃ r, M.mem r e ∧ ∀ q, M.mem q e → ent q r J := by
  obtain_dep ⟨r,hr,xr⟩ := fw.2.2 x hx
  obtain_dep ⟨_,Y,ry,pr⟩ := (rule _ _).mp xr
  refine ⟨r,hr,?_⟩
  intro q hq
  obtain_dep ⟨X,qx⟩ := code.1 q hq
  apply (code.2.2.2.2 q r X Y qx ry).mpr
  intro p px
  have hp := (code.2.1 q X qx).2.1.1 p px
  exact pr.1.2.1 x p hx ⟨hp.1,hp.2,top p hp.1⟩ pr.2.1

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
