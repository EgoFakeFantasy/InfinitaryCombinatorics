import Formalizations.UniversalNull.TwinReading
import Formalizations.UniversalNull.RelativeFront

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


include hw py ord step dst nt dense oe pre mark gen values nh hk in
theoremₛ front_of_acceptance {W' : M.Domain} (os : Cond_order_d M s R W')
    (accept : ∀ Γ, Generic_d M v L v Γ → AcceptsDense M s R G Γ)
    (ed : DenseLabels_d M s R E) :
    SeenFront M w P μ s E Δ ∧
      ∀ x, M.mem x P → ∀ p q, M.mem p s → M.mem q s → Seen M μ x p Δ → Seen M μ x q Δ →
        ∃ y, M.mem y s ∧ ent y p R ∧ ent y q R := by
  obtain_dep ⟨r,gr⟩ := gen.inhabited
  obtain_dep ⟨j,check,_⟩ := check_map_l oe zf gen gr
  obtain_dep ⟨bg,gd,ι,chk,inj,all,D',J',va,vt,cg,see,_⟩ :=
    mark_generic Z ord step dst nt dense oe pre mark gen gr j check
  have zn := preserves_zfc_l ord Z bg
  obtain_dep ⟨t',vh⟩ := name_value_l (R := L) (z := v) (U := first) nh
  obtain_dep ⟨E',gs,rf⟩ := values _ bg gd ι chk D' J' t' va vt vh
  obtain_dep ⟨Q',live⟩ := quotient_domain Z zn ι inj all gs s G
  obtain_dep ⟨V',oq,le⟩ := quotient_order Z zn ι inj all live os
  obtain_dep ⟨P',X',pw,hb,sys⟩ := identify_forest Z zn ι inj all gs live le rf
  have good := accept _ bg
  exact ⟨relative_front Z hw py zn ι inj all live oq hb le pw sys hk cg see good ed,
    fun _ hx _ _ hp hq => quotient_coherent py zn ι inj all live le pw sys hk cg see hx hp hq⟩

include py ord step dst nt dense oe pre mark gen values nh hk prep hv rel hs ht hu us ut tw in
theoremₛ marked_front (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ed : DenseLabels_d M s R E) :
    SeenFront M w P μ s E Δ ∧
      ∀ x, M.mem x P → ∀ p q, M.mem p s → M.mem q s → Seen M μ x p Δ → Seen M μ x q Δ →
        ∃ y, M.mem y s ∧ ent y p R ∧ ent y q R := by
  exact front_of_acceptance Z prep.omega py ord step dst nt dense oe pre mark gen values nh hk
    (prep.sys.localOrder hs) (fun _ bg => accepted_dense Z prep hv rel bg hs ht hu us ut tw enum onto) ed

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
