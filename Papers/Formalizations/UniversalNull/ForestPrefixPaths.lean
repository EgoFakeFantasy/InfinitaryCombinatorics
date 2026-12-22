import Formalizations.UniversalNull.SampledPrefix
import Formalizations.UniversalNull.SampleSection
import Formalizations.UniversalNull.ComparableSections
import Formalizations.UniversalNull.StageColumnsSection
import Formalizations.UniversalNull.PositiveCarrier

/-! The two actual sections into the random algebra agree over the prefix. The same sample supports every old key and its marked reading. -/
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
    (os : Cond_order_d M s R s) (pr : Projection_d pairs s R v L G)
open Support BooleanZF
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ r, KPair_d M x p r)
    (leg : ProjectSection_d pairs e J v L g i)
    (comp : Composite_d M W g f)
    (col : ProjectSection_d pairs s R v L G j)
    (alg : Cba_d pairs Y O z) (part : PositivePart_d M Y O z e J)
variable {Y₃ Z₃ X₃ A₃ T₃ b₃ W₃ C₃ K₃ c₃ f₃ D₃ V₃ F₃ E₃ L₃ Ψ₃ Φ₃ : M.Domain}
    (st : RandomStage_d pairs w P e J C X₃ Y₃ z A₃ T₃ b₃ W₃ C₃ K₃ c₃ f₃ D₃ V₃ F₃ E₃ L₃ Ψ₃ Φ₃)
    {K₄ L₄ z₄ I₃ J₃ : M.Domain}
    (labels : Cba_d pairs K₄ L₄ z₄) (labelPos : PositiveCarrier_d pairs K₄ L₄ z₄ s R b)
    (samplePos : PositivePart_d M D₃ V₃ z I₃ J₃)
    (na : Name_d M v A) (top : ∀ p, M.mem p v → ent p d L)

include hw py ord step dst nt dense oe pre values nh os onto coord leg comp col alg part st
    labels labelPos samplePos na top in
theoremₛ forest_prefix_paths :
    ∃ H F ν Z₁ p₀ p₁, BirthTable_d pairs w P s R v L d C W e J C A₃ L₃ C₃ H ∧
      (∀ q X, ent q X F ↔ M.mem q s ∧ EventClosure_d M C₃ K₃ H q X) ∧
      Cbh_d pairs K₄ L₄ z₄ D₃ V₃ z ν ∧ (∀ p q X, ent p X ν → ent q X ν → p = q) ∧
      (∀ x, M.mem x Z₁ ↔ ∃ a, ent a x ν) ∧ Compression.Old_d pairs D₃ V₃ z Z₁ ∧
      ProjectSection_d pairs I₃ J₃ s R p₀ F ∧ (∀ t x, ent t x F ↔ M.mem t s ∧ ent t x ν) ∧
      ProjectSection_d pairs I₃ J₃ e J p₁ Φ₃ ∧
      (∀ q t r y x, ent q t j → ent q r i → ent t y F → ent r x Φ₃ → y = x) ∧
      ∀ k, M.mem k w → ∀ μ, MarkRelation_d M v L d k P s C W e J μ →
        SampleSupport_d pairs w P μ s R e J k D₃ V₃ z Φ₃ F Ψ₃ := by
  have reads := local_forest_reads Z hw py ord step dst nt dense oe pre values nh os col.1
    enum onto na top
  have data := st
  obtain_dep ⟨_,_,_,_,_,_,_,_,big,_,hc,high,_,_,_,reg,ba,_⟩ := data
  obtain_dep ⟨A',R',z',fam,empty,le,small⟩ := ropen_completion_l zf os
  have eq := Z.1.eq_of_same_members z' z fun x => iff_of_false (empty x) (reg.2.1 x)
  subst z'
  have sm : Regular_d M s R A' R' z := ⟨fam,empty,le⟩
  obtain_dep ⟨H,F,Q,n,u,Z₁,table,img,_,_,sup⟩ :=
    initial_sample Z hw py st reads os (fun _ _ xy => ((part.2 _ _).mp xy).1)
      labelPos.2.2.1 labelPos.2.2.2 sm small enum onto
  obtain_dep ⟨ν,p₀,hom,inj,proj,read,ran⟩ :=
    sample_section Z enum onto os labelPos.2.2.1 labelPos.2.2.2 big hc high reg ba sm small
      (fun _ _ h => ((table _ _).mp h).1) img labels labelPos.1 samplePos
  obtain_dep ⟨p₁,other⟩ := stage_columns_section Z st ⟨_,_,_,alg,part⟩ samplePos
  obtain_dep ⟨_,_,events,_,_,_,_,_,_,_,_,old⟩ := img
  refine ⟨H,F,ν,Z₁,p₀,p₁,table,events,hom,inj,ran,old,proj,read,other,?_,sup⟩
  intro q t r y x qt qr ty rx
  refine comparable_paths Z enum onto ord ba samplePos col proj leg other ?_ qt qr ty rx
  intro q t r y x qt qr ty rx
  exact sampled_prefix_le Z ord step dst nt dense pre values nh enum onto coord leg comp col alg part
    st table qt qr rx (hom.function.output_mem_of_pairMember ((read _ _).mp ty).2)
    (((events _ _).mp ty).2)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
