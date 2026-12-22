import Formalizations.UniversalNull.PackedTree
import Formalizations.UniversalNull.FilterRealization

/-! The language of paired generic filters uses only old rectangular events and ground relations. -/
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

def PairedInputs (M : Structure.{u}) (w P h l Φ Ψ Φ₂ Ψ₂ I J : M.Domain)
    (α₀ β₀ : M.Domain → Prop) : Prop :=
  (∀ p i j, Entry_d M p i Φ → Entry_d M i j Φ₂ → (α₀ i ↔ β₀ j)) ∧
  ∃ ξ₀, Generic_d M I J I ξ₀ ∧ (∀ p j, Entry_d M p j Φ₂ → (β₀ j ↔ ξ₀ p)) ∧
    ∀ U i, Entry_d M U i Ψ → (α₀ i ↔ ∃ A X, RectBelow_d M w P h l U A X ∧
      (∃ p, Entry_d M A p Ψ ∧ ξ₀ p) ∧ ∃ q, Entry_d M X q Ψ₂ ∧ β₀ q)

theoremₛ read_stage_up {N N' : Structure.{u}} {e : M.Domain → N.Domain} {y : N.Domain}
    {j : M.Domain → N'.Domain} (κ : N.Domain → N'.Domain)
    (ki : Function.Injective κ) (ka : ∀ a y, N'.mem y (κ a) ↔ ∃ x, N.mem x a ∧ κ x = y)
    (over : ∀ t, κ (e t) = j t) (read : ReadsStage M N e w Φ Ψ Ω α₀ y) :
    ReadsStage M N' j w Φ Ψ Ω α₀ (κ y) := by
  refine ⟨read.1,?_⟩
  intro U i ui
  rw [← over w,← over U]
  exact (read.2 U i ui).trans (image_tree_iff κ ki ka).symm

include hw py stage stage₂ split Z₂ in
theoremₛ paired_by_points (ei : Function.Injective e)
    (ea : ∀ a y, N₂.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {x' y' z' : N₂.Domain}
    (rx : BitRead_d N₂ (e w) (e h) z' x') (ry : BitRead_d N₂ (e w) (e l) z' y')
    (gx : Generic_d M I J I ξ₀)
    (horiz : ReadsStage M N₂ e w Φ Ψ Ω ξ₀ x')
    (vert : ReadsStage M N₂ e w Φ₂ Ψ₂ ξ₀ β₀ y')
    (packed : ReadsStage M N₂ e w Φ Ψ Ω α₀ z') :
    PairedInputs M w P h l Φ Ψ Φ₂ Ψ₂ I J α₀ β₀ := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,map,_⟩ := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,map₂,_⟩ := stage₂
  refine ⟨fun p i j pi ij => (packed.1 _ _ pi).trans
    (((vert.1 _ _ ij).trans (horiz.1 _ _ pi)).symm),ξ₀,gx,vert.1,?_⟩
  intro U i ui
  rw [packed.2 _ _ ui,packed_tree Z hw py Z₂ e ei ea split rx ry (map.2 _ _ ui).1]
  constructor
  · rintro ⟨A,X,rect,ha,hx⟩
    obtain_dep ⟨p,_,ap⟩ := map.1 A rect.1
    obtain_dep ⟨q,_,xq⟩ := map₂.1 X rect.2.1
    exact ⟨A,X,rect,⟨p,ap,(horiz.2 _ _ ap).mpr ha⟩,q,xq,(vert.2 _ _ xq).mpr hx⟩
  rintro ⟨A,X,rect,⟨p,ap,gp⟩,q,xq,gq⟩
  exact ⟨A,X,rect,(horiz.2 _ _ ap).mp gp,(vert.2 _ _ xq).mp gq⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
