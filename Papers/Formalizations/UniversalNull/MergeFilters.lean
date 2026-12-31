import Formalizations.UniversalNull.PairedInputs
import Formalizations.UniversalNull.FubiniThrough

/-! Pack two successive full random filters over the same base. The output records every prescribed section whose closed core is met. -/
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

include hw py stage gen gb onto part gg stage₂ part₂ split values gx gb₂ ti ta sx horizontal track vert gy

theoremₛ merge_filters :
    ∃ α₀, Generic_d M I J I α₀ ∧ paired α₀ endPt ∧
      ∀ Y, M.mem Y D → ∀ s, hit Y s → (Ext).mem s A' →
        ∀ K U, Closed_d Ext (ι w) P' K → (Ext).MemberSubset K s →
          (∀ z, (Ext).mem z U ↔ (Ext).mem z P' ∧ ¬ (Ext).mem z K) →
          ∀ O v, VerticalOpen_d (mid) (θ (ι w)) P₂ (θ P') (θ (ι h)) (θ (ι l)) (θ U) x₂ O →
            (∀ y, (mid).mem y v ↔ (mid).mem y P₂ ∧ ¬ (mid).mem y O) → Γ₁ v → α₀ Y := by
  obtain_dep ⟨z₁,nat₁,r₁⟩ := factor_random Z hw py gen gb stage ι values
  obtain_dep ⟨z₂,nat₂,r₂⟩ := factor_random Z hw py gx gb₂ stage₂ (θ ∘ ι) vert
  have st := stage
  have st₂ := stage₂
  obtain_dep ⟨od,_⟩ := st
  obtain_dep ⟨oi,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := st₂
  have ge := input_generic Z gx vert.2.2.2.1 vert.2.2.2.2.1 gb₂ stage₂ part₂ gy
  have z₃ := preserves_zfc_l (part_order Z ba (fun _ h => h) part₂) Z ge
  obtain_dep ⟨κ,ki,ka,_,y,sy,ty⟩ := input_bridge Z oi gx vert.2.2.2.1 vert.2.2.2.2.1
    gb₂ stage₂ (θ ∘ ι) vert.1 enum onto r₂ part₂ gy nat₂
  have split₁ := image_bit_split Z z₁ ι values.2.1 values.2.2.1 split
  have split₂ := image_bit_split z₁ z₂ θ ti ta split₁
  have split₃ := image_bit_split z₂ z₃ κ ki ka split₂
  obtain_dep ⟨z,_,rx,ry⟩ := merge_bits z₃ split₃ ((image_subset_iff_l κ ki ka).mpr sx) sy
  have first := point_escapes z₁ nat₁ r₁.2.1.1 r₁ θ ti ta gg track
  have second := point_escapes z₂ nat₂ r₂.2.1.1 r₂ κ ki ka gy ty
  have safe := fubini_point z₁ nat₁ r₁.2.1.1 z₂ θ ti ta nat₂ r₂.2.1.1 z₃ κ ki ka split₁
    ((r₂.2.1.1 _).mpr sx) first second rx ry
  have full := composite_members θ ti ta κ ki ka
  obtain_dep ⟨α₀,ga,packed,lift⟩ := point_realizes Z hw py od gen gb stage ι enum onto part values
    (κ ∘ θ) z₃ safe (ki.comp ti) full
  have xx := read_stage_up (j := (κ ∘ θ) ∘ ι) κ ki ka (fun _ => rfl) horizontal
  have yy := read_input_filter Z hw py gx gb₂ stage₂ (θ ∘ ι) enum onto gy vert κ ki ka ty
  have all := composite_members ι values.2.1 values.2.2.1 (κ ∘ θ) (ki.comp ti) full
  refine ⟨α₀,ga,paired_by_points Z hw py stage z₃ ((κ ∘ θ) ∘ ι) stage₂ split
    ((ki.comp ti).comp values.2.1) all rx ry gx xx yy packed,?_⟩
  intro Y hy s ys sa K U ck ks comp O v vo cut gv
  exact lift Y hy s ys sa K ck ks (merge_through z₁ z₂ θ ti ta nat₂ z₃ κ ki ka
    split₁ comp vo cut (ty v gv) rx ry)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
