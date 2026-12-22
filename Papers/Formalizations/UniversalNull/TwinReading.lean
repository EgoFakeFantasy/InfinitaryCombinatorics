import Formalizations.UniversalNull.MarkGeneric
import Formalizations.UniversalNull.QuotientVotes
import Formalizations.UniversalNull.RelativeStep
import Formalizations.UniversalNull.IdentifyForest
import Formalizations.UniversalNull.QuotientSplit

/-! Simultaneous separation of all branches and consistency of the ground label table, for the actual two-step forest above the shared base. -/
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

include gen in
theoremₛ twin_reading (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (gr : Δ r) (j : M.Domain → (Stage).Domain)
    (check : ∀ x t, Check_d M r x t → Qval_d M e J e Δ t (j x)) :
    (∃ f, GoodVotes M (Stage) (pairing (preserves_zfc_l oe Z gen)) j w P μ H δ s Δ f) ∧
    ∀ x, M.mem x P → ∀ p q, M.mem p s → M.mem q s → Seen M μ x p Δ → Seen M μ x q Δ →
      ∃ y, M.mem y s ∧ ent y p R ∧ ent y q R := by
  obtain_dep ⟨bg,gd,ι,chk,inj,all,D',J',va,vt,cg,see,σ',si,sf,fix,Y,gy⟩ :=
    mark_generic Z ord step dst nt dense oe pre mark gen gr j check
  have zn := preserves_zfc_l ord Z bg
  obtain_dep ⟨t',vh⟩ := name_value_l (R := L) (z := v) (U := first) nh
  obtain_dep ⟨E',gs,rf⟩ := values _ bg gd ι chk D' J' t' va vt vh
  obtain_dep ⟨Q',V',H',K',live,oq,le,bits,law,split⟩ := quotient_split Z prep hv rel bg
    hs ht hu us ut tw zn ι inj all gs low diff hi hj ne ri rj copy enum onto
  obtain_dep ⟨P',X',pw,hb,sys⟩ := identify_forest Z zn ι inj all gs live le rf
  refine ⟨quotient_votes Z prep.omega py zn ι inj all live oq hb pw sys hk cg see bits law split
    (preserves_zfc_l oe Z gen) j σ' si sf fix gy,?_⟩
  intro x hx p q hp hq vp vq
  exact quotient_coherent py zn ι inj all live le pw sys hk cg see hx hp hq vp vq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
