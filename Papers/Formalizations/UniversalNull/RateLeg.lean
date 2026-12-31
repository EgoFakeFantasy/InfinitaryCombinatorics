import Formalizations.UniversalNull.LiftedRateDigits
import Formalizations.UniversalNull.LinkedMarginal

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

set_option maxHeartbeats 710000 in
include hw py gen gb stage onto old gen₀ gb₀ gg₀ gg₁ path lo hi raw leg data ns nt lift₀ lift₁
    vals₀ vals₁ vcheck vv baseLeg topLeg sm ag lm vi vf av in
theoremₛ rate_leg : Agrees_d out₁ a' (vι hᵣ) v'₁ := by
  have vA := vals₀.2.2.2.1
  have vT := vals₀.2.2.2.2.1
  have va := vals₁.2.2.2.1
  have vt := vals₁.2.2.2.2.1
  have sq := star_filter_leg Z gen va vt gb stage old gen₀ vA vT gb₀ gg₀ gg₁ path lo hi raw leg
  have co := base_filter_leg Z gen va vt gb stage old gen₀ vA vT gb₀ gg₀ gg₁ path sq baseLeg.2
  obtain_dep ⟨a₄,sv⟩ := name_value_l (R := R₀) (z := B₀) (U := Ξ₀) ns.1
  obtain_dep ⟨a₅,tv⟩ := name_value_l (R := R) (z := B) (U := Ω) nt.1
  obtain_dep ⟨j,ji,jf,comm,margin⟩ := linked_marginal Z old.1 stage.1 baseLeg.1 gen₀
    old.2.1 old.2.2.1 gen baseLeg.2 co gb e vals₀.1 ι vals₁.1 stage.2.1 stage.2.2.1
    vals₁.2.1 vals₁.2.2.1 nt sm ag sv tv
  obtain ⟨oi,hc,roof⟩ := full_stage_order Z old lo
  obtain ⟨oi',hc',roof'⟩ := full_stage_order Z stage hi
  have gs := input_generic Z gen₀ vA vT gb₀ old lo gg₀
  have gt := input_generic Z gen va vt gb stage hi gg₁
  obtain_dep ⟨p,gp⟩ := gt.inhabited
  have gc := gt.upward _ _ gp hc' (roof' _ (gt.proper _ gp).1)
  have ext := section_extension Z oi oi' topLeg.1 hc roof gt topLeg.2 gc vι vcheck
  rw [linked_filters Z oi gs gt topLeg.2 leg] at ext
  obtain_dep ⟨uι,ucheck,ui,uf,r,ri,rf,over,read⟩ := ext
  obtain_dep ⟨u'₀,vu⟩ := name_value_l (R := J₀) (z := I₀) (U := in₀) lift₀.1
  have left := read_charge Z oi gs hc roof uι ucheck (lift_charge Z hw py enum onto old ns lo lift₀) vu
  have right := read_charge Z oi' gt hc' roof' vι vcheck (lift_charge Z hw py enum onto stage nt hi lift₁) vv
  have Z₀ := preserves_zfc_l oi Z gs
  have Z₁ := preserves_zfc_l oi' Z gt
  have nat := image_omega_kp_l uι ui uf zf (ZF.modelsKP (ZFC.models_zf_l Z₀)) hw
  have first := transfer_charge Z₀ Z₁ r ri rf nat left
  rw [over,over,over,over] at first
  rw [qval_unique_l av (read _ _ _ vu lm)]
  intro x y a xy xa
  obtain_dep ⟨x,y,xy₀,rfl,rfl⟩ := image_entry_pull_l kp Z₁.1 vι vi vf xy
  have hom := data.2.2.2.2.2.1
  obtain_dep ⟨d,_,yd⟩ := right.1.choose_spec.2.2.2 _
    ((image_member_l vι vi vf).mpr (hom.function.output_mem_of_pairMember xy₀))
  refine ⟨d,yd,?_⟩
  apply cost_digit_agreement Z₁ vι vi vf (first.2.1 _ _ xa).1 (right.2.1 _ _ yd).1 xa yd
  intro n hn i hi₀ l hl dig dig'
  rw [← over,← over,← over] at dig
  exact lifted_rate_digits Z hw py gen gb stage ι enum onto old gen₀ gb₀ e j ji jf comm gg₀ gg₁ path sq co
    lo hi data lift₀ lift₁ vals₀ vals₁ sv tv margin uι ucheck vι vcheck vu vv xy₀ n hn i hi₀ l hl
    ((cost_digit_image Z₀ Z₁ r ri rf).mp dig) dig'

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
