import Formalizations.UniversalNull.RateLeg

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
    (hom : BooleanZF.Cbh_d pairs K₀ E₀ o D V z h)
    (sub : M.MemberSubset I K₀) (sup : BooleanZF.Bsup_d pairs K₀ E₀ I Y)
    (yy : ent Y y h)
variable {B₀ : M.Domain} (rows : OpenTiles_d pairs w P B₀ K₀ E₀ Φ₁ Ψ₁ L I)
    (cell : ∀ U j j', ent U j Ψ₁ → ent j j' h → ent U j' Ψ)
    {Ξ₀ : M.Domain → Prop} (seen : ∀ p i i', ent p i Φ₁ → ent i i' h →
      ∀ s, hit i' s ↔ (Ext).mem s A' ∧ Ξ₀ p)
variable {R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ o A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁)
    (ord₀ : Cond_order_d M B₀ R₀ B₀) (gen₀ : Generic_d M B₀ R₀ B₀ Ξ₀)
local_alias "Mid" => extension_l M zf B₀ R₀ B₀ Ξ₀
local_alias "mz" => preserves_zfc_l ord₀ Z gen₀
local_alias "med" => kpair_interpretation_l Mid (And.left mz) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l mz)))
local_alias "prev" => Prefix.InFiber M Z B₀ R₀ Ξ₀
variable {A₀' T₀' P₀' X₀' Y₀' L₀' O₀' : (Mid).Domain}
    (va₀ : Qval_d M B₀ R₀ B₀ Ξ₀ A₀ A₀') (vt₀ : Qval_d M B₀ R₀ B₀ Ξ₀ T₀ T₀')
    (gb₀ : Ξ₀ b₀) (vp₀ : Qval_d M B₀ R₀ B₀ Ξ₀ t₀ P₀')
    (e : M.Domain → (Mid).Domain)
    (ce : ∀ x t, Check_d M b₀ x t → Qval_d M B₀ R₀ B₀ Ξ₀ t (e x))
    (ei : Function.Injective e)
    (ef : ∀ q v, (Mid).mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    (nat₀ : (Mid).IsOmega (e w)) (rand₀ : Full_d med (e w) P₀' A₀' T₀')
    (j : (Mid).Domain → (Ext).Domain) (ji : Function.Injective j)
    (jf : ∀ a y, (Ext).mem y (j a) ↔ ∃ x, (Mid).mem x a ∧ j x = y)
    (comm : ∀ a, j (e a) = ι a)


variable {Γ₀ : (Mid).Domain → Prop} {Γ₁ : (Ext).Domain → Prop}
    (gg₀ : Generic_d Mid A₀' T₀' A₀' Γ₀)
    (gg₁ : Generic_d Ext A' T' A' Γ₁)
    (path : InputPath_d pairs K₀ E₀ o Φ₁ Ψ₁ D V z Φ Ψ Δ h)
    (sq : ∀ X Y, ent X Y h →
      (InputFilter Z B R D Ω Γ₁ Y ↔ InputFilter Z B₀ R₀ K₀ Ξ₀ Γ₀ X))
    (co : ∀ p v, ent p v Δ → (Ω v ↔ Ξ₀ p))
    {I₀ J₀ I₁ J₁ : M.Domain}
    (lo : PositivePart_d M K₀ E₀ o I₀ J₀) (hi : PositivePart_d M D V z I₁ J₁)
    (raw : ∀ X Y, ent X Y l ↔ M.mem X I₀ ∧ ent X Y h)
    (leg : ∀ X Y, ent X Y l →
      (InputFilter Z B R D Ω Γ₁ Y ↔ InputFilter Z B₀ R₀ K₀ Ξ₀ Γ₀ X))
open Samples Samples.Pricing Samples.Average Samples.Disintegration Birth YesMetaZFC.SetTheory.InnerModel
variable {K₄ H₄ z₄ D₄ V₄ F₄ h₄ χ₄ Y₄ L₄ o₄ δ₄ j₄ X₄ σ₄ s₄ u₄
          K₅ H₅ z₅ D₅ V₅ F₅ h₅ χ₅ Y₅ L₅ o₅ δ₅ j₅ X₅ σ₅ s₅ u₅
          Λ₄ Δ₄ g₄ N₄ O₄ I₄ J₄ m₄ n₄ hᵣ : M.Domain}
variable (data : RatedSquare_d pairs w P N₄ O₄ I₄ J₄ z₅ Λ₄ Δ₄ K₄ H₄ z₄ D₄ V₄ X₄ h₄ χ₄ δ₄ Y₄ K₅ H₅ D₅ V₅ X₅ h₅ χ₅ δ₅ Y₅ m₄ n₄ hᵣ)
    (ns : NamedCharge_d M w B₀ R₀ b₀ Y₄ L₄ o₄ σ₄)
    (nt : NamedCharge_d M w B R b Y₅ L₅ o₅ σ₅)
    (lift₀ : StateLift_d pairs B₀ R₀ b₀ A₀ T₀ t₀ C₀ S₀ K₀ E₀ o I₀ J₀ σ₄ u₄ w K₄ H₄ z₄ D₄ V₄ F₄ I₄ J₄ h₄ g₄ Λ₄ Δ₄ X₄ χ₄ Y₄ L₄ o₄ δ₄ j₄)
    (lift₁ : StateLift_d pairs B R b A T t C S D V z I₁ J₁ σ₅ u₅ w K₅ H₅ z₅ D₅ V₅ F₅ I₄ J₄ h₅ g₄ Λ₄ Δ₄ X₅ χ₅ Y₅ L₅ o₅ δ₅ j₅)
    (vals₀ : FactorValue Z B₀ R₀ b₀ A₀ T₀ t₀ Ξ₀ e A₀' T₀' P₀')
    (vals₁ : FactorValue Z B R b A T t Ω ι A' T' P')
    {a₄ : (Mid).Domain} {a₅ : (Ext).Domain}
    (sv : Qval_d M B₀ R₀ B₀ Ξ₀ σ₄ a₄) (tv : Qval_d M B R B Ω σ₅ a₅)
    (margin : Marginal_d Ext (ι m₄) (j a₄) a₅)
local_alias "in₀" => InputFilter Z B₀ R₀ K₀ Ξ₀ Γ₀
local_alias "in₁" => InputFilter Z B R D Ω Γ₁
local_alias "out₀" => extension_l M zf I₀ J₀ I₀ in₀
local_alias "out₁" => extension_l M zf I₁ J₁ I₁ in₁
variable (uι : M.Domain → (out₀).Domain)
    (ucheck : ∀ x s, Check_d M C₀ x s → Qval_d M I₀ J₀ I₀ in₀ s (uι x))
    (vι : M.Domain → (out₁).Domain)
    (vcheck : ∀ x s, Check_d M C x s → Qval_d M I₁ J₁ I₁ in₁ s (vι x))
    {u'₀ : (out₀).Domain} {v'₁ : (out₁).Domain}
    (vu : Qval_d M I₀ J₀ I₀ in₀ u₄ u'₀) (vv : Qval_d M I₁ J₁ I₁ in₁ u₅ v'₁)
variable {v₀ v₁ : M.Domain} (baseLeg : ProjectSection_d pairs B R B₀ R₀ p Δ)
    (topLeg : ProjectSection_d pairs I₁ J₁ I₀ J₀ q l)
    (sm : Nmap_d M Δ σ₄ v₀) (ag : NamedAgreement_d M B R b v₀ m₄ σ₅)
    (lm : Nmap_d M l u₄ v₁)
    (vi : Function.Injective vι)
    (vf : ∀ x y, (out₁).mem y (vι x) ↔ ∃ u, M.mem u x ∧ vι u = y)
    {a' : (out₁).Domain} (av : Qval_d M I₁ J₁ I₁ in₁ v₁ a')

include hw py stage onto old path lo hi raw data ns nt lift₀ lift₁ baseLeg topLeg sm ag lm in
theoremₛ natural_lift : NamedAgreement_d M I₁ J₁ C v₁ hᵣ u₅ := by
  obtain ⟨oi,hc,roof⟩ := full_stage_order Z old lo
  obtain ⟨oi',hc',roof'⟩ := full_stage_order Z stage hi
  have nv := nmap_name_l M zf (fun _ _ xy => topLeg.2.1.output_mem_of_pairMember xy) lm
  apply force_agreement Z oi' hc' roof' enum onto nv lift₁.1
  intro Γ gt vι vcheck vi vf a d av vv
  have gs := project_generic Z oi topLeg.1 gt
  have leg : ∀ X Y, ent X Y l → (Γ Y ↔ projected M I₀ J₀ q Γ X) := by
    intro X Y xy
    rw [← section_pull Z oi topLeg.2 gt]
    exact ⟨fun yes => ⟨Y,xy,yes⟩,fun ⟨U,xu,yes⟩ => topLeg.2.1.1.2 _ _ _ xu xy ▸ yes⟩
  obtain_dep ⟨Ω,gen,gb,ι,A',T',P',vals₁,Γ₁,gg₁,rfl⟩ := factor_filter Z stage enum onto hi gt
  obtain_dep ⟨Ξ₀,gen₀,gb₀,e,A₀',T₀',P₀',vals₀,Γ₀,gg₀,eq⟩ := factor_filter Z old enum onto lo gs
  rw [eq] at leg
  exact rate_leg Z hw py gen gb stage ι enum onto old gen₀ gb₀ e gg₀ gg₁ path lo hi raw leg data ns nt
    lift₀ lift₁ vals₀ vals₁ vι vcheck vv baseLeg topLeg sm ag lm vi vf av

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
