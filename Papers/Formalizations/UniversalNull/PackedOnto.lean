import Formalizations.UniversalNull.PackedActions
import Formalizations.UniversalNull.CompletePreimage
import Formalizations.UniversalNull.PackedHom

/-! The complete image contains the entire first-stage column algebra and every second-stage clopen. -/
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

include hw py stage onto part stage₂ split in
theoremₛ packing_surjective (bs : BooleanStage_d pairs B R) (hom : chom r)
    (act : PackedActs_d M w P h l Φ Ψ Φ₂ Ψ₂ r) :
    ∀ y, M.mem y D₂ → ∃ x, M.mem x D ∧ ent x y r := by
  have one := stage
  have two := stage₂
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,reg,ba,_,_,map,ff,_⟩ := one
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,reg₂,ba₂,_,_,map₂,_⟩ := two
  have bot := Z.1.eq_of_same_members z₂ z fun x => iff_of_false (reg₂.2.1 x) (reg.2.1 x)
  subst z₂
  obtainₛ Y,ran := ⟪ranₛ(r)⟫ via hom.function.1,hom.function.2.1
  have old := complete_image Z ba ba₂ hom ran
  obtain_dep ⟨δ,col,dh,generated⟩ := trivial_input Z hw py enum onto ba part stage₂
  obtain_dep ⟨N,closed,inv⟩ := complete_preimage Z dh old
  obtain_dep ⟨L,O,a,src,pos⟩ := bs
  have gen := stage_generated Z hw py src pos stage enum onto
  have horizontal : M.MemberSubset D N := by
    apply gen.2.2.2 N closed
    · intro p i _ _ pi
      obtain_dep ⟨j,_,ij⟩ := dh.function.2.2 _ (ff.output_mem_of_pairMember pi)
      have ij' := principal_input_column Z ba part stage₂ col
        ((positive_columns Z stage part).output_mem_of_pairMember pi) ij
      exact (inv i j ij).mpr ((ran j).mpr ⟨i,act.1 _ _ _ pi ij'⟩)
    intro U i ui
    have hi := (map.2 _ _ ui).2.1
    obtain_dep ⟨j,_,ij⟩ := dh.function.2.2 _ hi
    apply (inv i j ij).mpr
    apply (ran j).mpr
    by_cases eq : i = z
    · subst i
      exact ⟨z,(dh.function.1.2 _ _ _ dh.zero ij) ▸ hom.zero⟩
    have ij' := principal_input_column Z ba part stage₂ col ((part.1 i).mpr ⟨hi,eq⟩) ij
    obtain_dep ⟨W,pull⟩ := bit_pull Z w P h U
    obtain_dep ⟨t,_,wt⟩ := map.1 _ (bit_clopen Z hw py split.1.1 pull (map.2 _ _ ui).1)
    exact ⟨t,act.2.1 _ _ _ _ _ pull ui wt ij'⟩
  have all : M.MemberSubset D₂ Y := by
    apply generated.2.2.2 Y old
    · intro i j _ hi ij
      exact (inv _ _ ij).mp (horizontal i hi)
    intro U i ui
    obtain_dep ⟨W,pull⟩ := bit_pull Z w P l U
    obtain_dep ⟨t,_,wt⟩ := map.1 _ (bit_clopen Z hw py split.2.1.1 pull (map₂.2 _ _ ui).1)
    exact (ran _).mpr ⟨t,act.2.2 _ _ _ _ pull ui wt⟩
  intro y hy
  obtain_dep ⟨x,xy⟩ := (ran _).mp (all _ hy)
  exact ⟨x,hom.function.input_mem_of_pairMember xy,xy⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
