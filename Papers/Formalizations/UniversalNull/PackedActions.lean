import Formalizations.UniversalNull.SelectedEvents
import Formalizations.UniversalNull.FilterPullback
import Formalizations.UniversalNull.SplitGenerics

/-! Generator identities in the two-stage presentation of a random input. -/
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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
    (cols : StageColumns_d M B R f D Φ)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A')
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable (vp : Qval_d M B R B Ω t P')
    (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {O' C' L' U' V' : (Ext).Domain}
local_alias "mem'" => image_member_l ι inj all
local_alias "rand" => Full_d tar (ι w) P' A' T'
local_alias "ex" => fun u v => Expand_d (Ext) (ι w) P' (ι u) v
variable (nat : (Ext).IsOmega (ι w)) (random : rand)
variable (part : PositivePart_d M D V z I J)
    {Γ₀ : (Ext).Domain → Prop} (gg : Generic_d Ext A' T' A' Γ₀)
local_alias "atB" => extension_l M zf B R B
local_alias "chosen" => InputFilter Z B R D Ω Γ₀
local_alias "nextExt" => extension_l M zf I J I chosen
local_alias "nextOrd" => part_order Z alg (fun _ h => h) part
variable {σ₀ : M.Domain → Prop} (gc : Generic_d M C S C σ₀)
    (names : FactorNames_d M B R A T t)
    {N₂ : Structure.{u}} (Z₂ : N₂.Models ZFC) (e : M.Domain → N₂.Domain)
variable {α₀ β₀ ξ₀ : M.Domain → Prop}
local_alias "valB" => Qval_d M B R B
local_alias "atI" => extension_l M zf I J I
variable {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
variable (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z₂ A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (part₂ : PositivePart_d M D₂ V₂ z₂ I₂ J₂)
    (split : BitSplit_d pairs w h l)
variable (values : FactorValue Z B R b A T t Ω ι A' T' P')
    (gx : Generic_d M I J I ξ₀) (gb₂ : ξ₀ b₂)
local_alias "mid" => atI ξ₀
variable (θ : (Ext).Domain → (mid).Domain)
    (ti : Function.Injective θ) (ta : ∀ a y, (mid).mem y (θ a) ↔ ∃ x, (Ext).mem x a ∧ θ x = y)
    {x₂ Q₂ L₂ P₂ : (mid).Domain} (sx : (mid).MemberSubset x₂ (θ (ι w)))
    (horizontal : ReadsStage M (mid) (θ ∘ ι) w Φ Ψ Ω ξ₀ x₂)
    (track : Follows θ (ι w) Γ₀ x₂)
    (vert : FactorValue Z I J b₂ A₂ T₂ t₂ ξ₀ (θ ∘ ι) Q₂ L₂ P₂)
    {Γ₁ : (mid).Domain → Prop} (gy : Generic_d (mid) Q₂ L₂ Q₂ Γ₁)
local_alias "endPt" => InputFilter Z I J D₂ ξ₀ Γ₁
local_alias "lastExt" => extension_l M zf I₂ J₂ I₂ endPt
local_alias "paired" => PairedInputs M w P h l Φ Ψ Φ₂ Ψ₂ I J
open Birth
variable {Φ₀ Ψ₀ : M.Domain}
local_alias "alg₂" => BooleanZF.Cba_d pairs D₂ V₂ z₂
local_alias "chom" => BooleanZF.Cbh_d pairs D V z D₂ V₂ z₂
local_alias "pairLaw" => fun r => ∀ α₀ β₀ : M.Domain → Prop, Generic_d M I J I α₀ →
  Generic_d M I₂ J₂ I₂ β₀ → PairedInputs M w P h l Φ Ψ Φ₂ Ψ₂ I J α₀ β₀ →
  ∀ x y, ent x y r → (α₀ x ↔ β₀ y)

section
variable (M : Structure.{u})
set_predicate PackedActs_d / packedActs_m (w P h l Φ Ψ Φ₂ Ψ₂ r) in M :=
  ⟪(∀ p i j, entry_sat_l(p,i,Φ) → entry_sat_l(i,j,Φ₂) → entry_sat_l(i,j,r)) ∧
   (∀ U Y i j s, bitPull_sat_l(w,P,h,U,Y) → entry_sat_l(U,i,Ψ) → entry_sat_l(Y,j,Ψ) →
      entry_sat_l(i,s,Φ₂) → entry_sat_l(j,s,r)) ∧
   (∀ U Y i j, bitPull_sat_l(w,P,l,U,Y) → entry_sat_l(U,i,Ψ₂) → entry_sat_l(Y,j,Ψ) →
      entry_sat_l(j,i,r))⟫
end

include hw py stage onto part stage₂ part₂ split in
theoremₛ packed_actions (hom : chom r) (law : pairLaw r) :
    PackedActs_d M w P h l Φ Ψ Φ₂ Ψ₂ r := by
  have one := stage
  have two := stage₂
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,map,ff,_⟩ := one
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba₂,_,_,map₂,ff₂,_⟩ := two
  have send i j (hi : M.mem i D) (hj : M.mem j D₂)
      (ev : ∀ α β : M.Domain → Prop, Generic_d M I J I α → Generic_d M I₂ J₂ I₂ β →
        paired α β → (α i ↔ β j)) : ent i j r := by
    obtain_dep ⟨t,ht,it⟩ := hom.function.2.2 _ hi
    suffices t = j from this ▸ it
    apply eq_on_generics Z ba₂ part₂ enum onto ht hj
    intro β gb
    obtain_dep ⟨α,ga,pair⟩ := split_generic Z hw py stage enum onto part stage₂ part₂ split gb
    exact (law α β ga gb pair _ _ it).symm.trans (ev α β ga gb pair)
  refine ⟨?_,?_,?_⟩
  · intro p i j pi ij
    exact send i j (ff.output_mem_of_pairMember pi) (ff₂.output_mem_of_pairMember ij)
      (fun _ _ _ _ pair => pair.1 p i j pi ij)
  · intro U Y i j s pre ui yj is'
    apply send j s (map.2 _ _ yj).2.1 (ff₂.output_mem_of_pairMember is')
    intro α β _ gb pair
    obtain_dep ⟨ξ,cols,hor,_⟩ := selected_events Z hw py stage enum onto part stage₂ part₂ split pair gb
    exact (hor _ _ _ _ pre ui yj).trans (cols _ _ is').symm
  intro U Y i j pre ui yj
  apply send j i (map.2 _ _ yj).2.1 (map₂.2 _ _ ui).2.1
  intro α β _ gb pair
  obtain_dep ⟨_,_,_,ver⟩ := selected_events Z hw py stage enum onto part stage₂ part₂ split pair gb
  exact ver _ _ _ _ pre ui yj

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
