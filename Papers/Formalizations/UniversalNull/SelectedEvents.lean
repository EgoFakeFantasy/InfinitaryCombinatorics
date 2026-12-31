import Formalizations.UniversalNull.PairedInputs

/-! An event that uses only one track is read by exactly the corresponding random filter. -/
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

def ReadsClopens (M : Structure.{u}) (P Ψ : M.Domain) (α : M.Domain → Prop) :=
  (∃ i, Entry_d M P i Ψ ∧ α i) ∧
  (∀ A i, Entry_d M A i Ψ → α i → ∃ x, M.mem x A) ∧
  ∀ A i U j, Entry_d M A i Ψ → Entry_d M U j Ψ → M.MemberSubset A U → α i → α j

include hw py stage onto part in
theoremₛ reads_clopens (ga : Generic_d M I J I α₀) : ReadsClopens M P Ψ α₀ := by
  obtain_dep ⟨Ω,gen,gb,e,Q,L,X,val,Γ,gg,eq⟩ := factor_filter Z stage enum onto part ga
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,map,_⟩ := st
  have oi := part_order Z ba (fun _ h => h) part
  have z' := preserves_zfc_l oi Z ga
  obtain_dep ⟨a,ha⟩ := ga.inhabited
  obtain_dep ⟨j,cj,all,ji⟩ := check_map_l oi zf ga ha
  obtain_dep ⟨_,_,_,_,y,sy,_,read⟩ := realized_point Z hw py gen gb stage e enum onto
    part gg val ga eq ha j cj
  refine ⟨?_,?_,?_⟩
  · obtain_dep ⟨i,_,pi⟩ := map.1 _ (CantorMass.full hw P)
    refine ⟨i,pi,(read.2 _ _ pi).mpr ?_⟩
    intro n hn
    obtain_dep ⟨m,hm,rfl⟩ := (all w _).mp hn
    obtain_dep ⟨u,hu,ag⟩ := old_approx Z hw py z' j ji all sy hm
    exact ⟨j u,(image_member_l j ji all).mpr hu,ag⟩
  · intro A i ai gi
    obtain_dep ⟨n,_,hn⟩ := hw.1.1
    obtain_dep ⟨x,hx,_⟩ := (read.2 _ _ ai).mp gi (j n) ((image_member_l j ji all).mpr hn)
    obtain_dep ⟨v,hv,_⟩ := (all _ _).mp hx
    exact ⟨v,hv⟩
  intro A i U t ai ut sub gi
  apply (read.2 _ _ ut).mpr
  intro n hn
  obtain_dep ⟨x,hx,ag⟩ := (read.2 _ _ ai).mp gi n hn
  exact ⟨x,(image_subset_iff_l j ji all).mpr sub x hx,ag⟩

include hw py stage onto part stage₂ part₂ split in
theoremₛ selected_events (pair : paired α₀ β₀) (gb : Generic_d M I₂ J₂ I₂ β₀) :
    ∃ ξ : M.Domain → Prop, (∀ p j, ent p j Φ₂ → (β₀ j ↔ ξ p)) ∧
      (∀ U Y i j, BitPull_d M w P h U Y → ent U i Ψ → ent Y j Ψ → (α₀ j ↔ ξ i)) ∧
      (∀ U Y i j, BitPull_d M w P l U Y → ent U i Ψ₂ → ent Y j Ψ → (α₀ j ↔ β₀ i)) := by
  obtain_dep ⟨_,ξ,gx,cols,read⟩ := pair
  obtain_dep ⟨⟨a,pa,ga⟩,first,mono⟩ := reads_clopens Z hw py stage enum onto part gx
  obtain_dep ⟨⟨b,pb,gb'⟩,second,mono₂⟩ := reads_clopens Z hw py stage₂ enum onto part₂ gb
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,map,_⟩ := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,map₂,_⟩ := stage₂
  refine ⟨ξ,cols,?_,?_⟩
  · intro U Y i j pre ui yj
    rw [read _ _ yj]
    constructor
    · rintro ⟨A,X,rect,⟨p,ap,gp⟩,q,xq,gq⟩
      obtain_dep ⟨y,hy⟩ := second _ _ xq gq
      refine mono _ _ _ _ ap ui ?_ gp
      intro x hx
      obtain_dep ⟨t,tw,tx,ty⟩ := merge_bits Z split ((py _).mp (rect.1.1 x hx))
        ((py _).mp (rect.2.1.1 y hy))
      have ht := (py t).mpr tw
      exact (bit_hit Z split.1.1 pre ht tx).mp (rect.2.2 t ht x hx y hy tx ty)
    intro gi
    exact ⟨U,P,⟨(map.2 _ _ ui).1,CantorMass.full hw P,fun t ht x hx _ _ tx _ =>
      (pre t).mpr ⟨ht,x,hx,tx⟩⟩,⟨i,ui,gi⟩,b,pb,gb'⟩
  intro U Y i j pre ui yj
  rw [read _ _ yj]
  constructor
  · rintro ⟨A,X,rect,⟨p,ap,gp⟩,q,xq,gq⟩
    obtain_dep ⟨x,hx⟩ := first _ _ ap gp
    refine mono₂ _ _ _ _ xq ui ?_ gq
    intro y hy
    obtain_dep ⟨t,tw,tx,ty⟩ := merge_bits Z split ((py _).mp (rect.1.1 x hx))
      ((py _).mp (rect.2.1.1 y hy))
    have ht := (py t).mpr tw
    exact (bit_hit Z split.2.1.1 pre ht ty).mp (rect.2.2 t ht x hx y hy tx ty)
  intro gi
  exact ⟨P,U,⟨CantorMass.full hw P,(map₂.2 _ _ ui).1,fun t ht _ _ y hy _ ty =>
    (pre t).mpr ⟨ht,y,hy,ty⟩⟩,⟨a,pa,ga⟩,i,ui,gi⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
