import Formalizations.UniversalNull.MaskedMajorant

/-! In the intermediate model, a positive conditional rate forces the right-hand section of the common event. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
open Forest Insertion Samples.Disintegration RandomInput
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ₁ Φ₁)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
variable {Q₂ u₂ Z₁ L₁ O₁ Ω φ κ : M.Domain}
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (table₂ : ActualTable_d zf w I J b₂ W₂ t₂ A₂ T₂ D₂ F₂ z V₂ K₂ Q₂ X₂)
    (cols : PriceColumns_d pairs D V z I J K₂ H₂ z D₂ V₂ F₂ Φ₂ δ j)
open Prefix Compression
variable {I₀ J₀ h₀ h₂ Λ g₀ : M.Domain}
    (basis : CellBasis_d pairs w P N O I₀ J₀ z g₀ Λ Θ)
    (mask : MaskColumn_d pairs w P N I₀ Λ B R b t C S D h₀)
    (mask₂ : MaskColumn_d pairs w P N I₀ Λ I J b₂ t₂ C₂ S₂ D₂ h₂)
open Support
variable {Z₀ L₀ a' : M.Domain}
variable {δ' j' : M.Domain}
    (lo : RandomLayer_d zf w P N I₀ J₀ Λ z Z₀ L₀ a₀ B R b K H D V I J C Φ Ψ F δ' j' h₀ X)
    (hi : RandomLayer_d zf w P N I₀ J₀ Λ z D V z I J C K₂ H₂ D₂ V₂ I₂ J₂ C₂ Φ₂ Ψ₂ F₂ δ j h₂ X₂)
variable {B₀ R₀ H₀ D₀ F₀ Φ₀ Ψ₀ δ₀ j₀ h₁ B₃ R₃ b₃ H₃ K₃ D₃ V₃ I₃ J₃ C₃ Φ₃ Ψ₃ F₃ δ₁ j₃ h₃ X₃ χ χ₂ : M.Domain}
    (lower : RandomLayer_d zf w P N I₀ J₀ Λ z Y L o B₀ R₀ b₀ K₀ H₀ D₀ V₀ B₃ R₃ b₃ Φ₀ Ψ₀ F₀ δ₀ j₀ h₁ X₁)
    (upper : RandomLayer_d zf w P N I₀ J₀ Λ z D₀ V₀ z B₃ R₃ b₃ K₃ H₃ D₃ V₃ I₃ J₃ C₃ Φ₃ Ψ₃ F₃ δ₁ j₃ h₃ X₃)
    (chart : RealizesChange_d pairs w P U m)
variable {B₄ R₄ b₄ K₄ H₄ D₄ V₄ I₄ J₄ C₄ Φ₄ Ψ₄ F₄ δ₄ j₄ h₄ X₄ Z₄ L₄ o₄ : M.Domain}
    {l₀ l₁ i₀ i₁ : M.Domain}
    (root : RandomLayer_d zf w P N I₀ J₀ Λ z Z₄ L₄ o₄ B₄ R₄ b₄ K₄ H₄ D₄ V₄ I₄ J₄ C₄ Φ₄ Ψ₄ F₄ δ₄ j₄ h₄ X₄)
    (left : ProjectSection_d pairs B₀ R₀ B₄ R₄ p i₀)
    (right : ProjectSection_d pairs B R B₄ R₄ q i₁)
    (path₀ : InputPath_d pairs D₄ V₄ z Φ₄ Ψ₄ D₀ V₀ z Φ₀ Ψ₀ i₀ l₀)
    (path₁ : InputPath_d pairs D₄ V₄ z Φ₄ Ψ₄ D V z Φ Ψ i₁ l₁)
    (ha : M.mem a Y)
    (ns : NamedCharge_d M w B R b Y L o σ)
    (truth : CellTruth_d pairs B R b Y L σ a i₀ i₁)
    (lift : SampledLift_d zf w P N I₀ J₀ z g₀ Λ Θ B R b K H X C I J D V F h₀ Y L o K₀ H₀ D₀ V₀ δ₀ j₀ h₁ X₁ χ σ u)
local_alias "extB" => extension_l M zf B R B
local_alias "qv" => Qval_d M B R B
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "checkB" => fun Γ (e : M.Domain → (extB Γ).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M B R B Γ s (e x)
variable {Γ : M.Domain → Prop} (gs : Generic_d M B R B Γ)
    (e : M.Domain → (extB Γ).Domain) (chk : checkB Γ e)
    (inj : Function.Injective e) (all : ∀ X y, (extB Γ).mem y (e X) ↔ ∃ p, M.mem p X ∧ e p = y)
    (zz : (extB Γ).Models ZFC)
    {σ' τ' f' a₁' r' s' t' : (extB Γ).Domain}
    (vσ : qv Γ σ σ') (co : Composite_d (extB Γ) (e δ₀) σ' τ')
    (ct : Charge_d (ip zz) (e w) (e K₀) (e H₀) (e z) τ')
    (int : SectionIntegral_d (ip zz) (e w) (e K₀) (e H₀) (e z) τ' (e X₁) f')
    (na : NamedCharge_d M w B R b D V z α)
    (ta : TruthDigits_d M w B R b α D K X) (va : qv Γ α a₁')
open YesMetaZFC.SetTheory.InnerModel
variable {F₁ : M.Domain} {A' T' P' v' : (extB Γ).Domain}
    (gb : Γ b) (vals : FactorValue Z B R b A T t Γ e A' T' P')
    {Ξ' : (extB Γ).Domain → Prop} (gg : Generic_d (extB Γ) A' T' A' Ξ')
    (rates : FactorRate_d (ip zz) v' σ' A' T' P' (e w) (e K₀) (e H₀) (e z) (e D₀)
      (e V₀) (e F₁) (e I₀) (e J₀) (e h₁) (e g₀) (e Λ) (e Θ) (e X₁) (e χ) (e Y) (e L) (e o)
      (e δ₀) (e j₀))

set_option maxHeartbeats 800000 in
include hw py onto stage table basis mask lo lower root left right path₀ path₁ ha ns truth gs
    vσ gb vals gg rates in
theoremₛ rate_confined (xy : ent x y l₁) (xv : ent x v l₀) (ay : ent a a' j₀)
    (m : Meet_d pairs D₀ V₀ v a' d) (dd : ent d d χ)
    (hit : ∃ p, Ξ' p ∧ ChargeAt_d (extB Γ) A' T' P' v' (e d) p) :
    InputFilter Z B R D Γ Ξ' y := by
  obtain_dep ⟨α,na,ta,_⟩ := actual_charge Z hw py stage table enum onto
  obtain_dep ⟨a₁',va⟩ := name_value_l (R := R) (z := B) (U := Γ) na.1
  obtain_dep ⟨_,nt,_,_,K',H',g',ρ',τ',f',u',ro,ba,data,_,read,_,price,comp,input⟩ := rates
  obtain_dep ⟨G,ev,image,mg⟩ := section_evaluation Z hw py gs gb stage table na ta e vals va ro ba data
  obtain_dep ⟨_,nat,rnd⟩ := factor_random Z hw py gs gb stage e vals
  obtain_dep ⟨seq,surj⟩ := extension_countable_l zf (B := B) (R := R) (z := B) (G := Γ) enum onto
  have inj := vals.2.1
  have all := vals.2.2.1
  have hy := path₁.1.function.output_mem_of_pairMember xy
  obtain_dep ⟨y',hy',yy⟩ := ev.function.2.2 _ ((image_member_l e inj all).mpr hy)
  have onmask : ∀ i r, ent i r h₀ → ∀ W', Entry_d (extB Γ) (e i) W' ρ' → Entry_d (extB Γ) (e r) W' G := by
    intro i r ir W' iw
    have cols := mask
    obtain_dep ⟨_,_,_,_,_,_,ff,_⟩ := cols
    exact (image _ (ff.output_mem_of_pairMember ir) _).mpr
      (known_mask Z hw py gs gb stage e vals basis mask read iw ir)
  obtain_dep ⟨rand,reg,_,_,book,code⟩ := show CellBasis_d pairs w P N O I₀ J₀ z g₀ Λ Θ from basis
  have covers := covers_after Z hw py rand reg book code zz e inj all
  have bound (V' : (extB Γ).Domain) := masked_majorant (W' := V') Z hw py enum onto basis lo lower root left right path₀ path₁ ha ns truth
    gs e vals.1 inj all zz vσ comp price na ta va data input ev mg onmask xy xv ay m dd yy
  obtain_dep ⟨p,gp,py'⟩ := dominated_mask_hit zz nat ba ((image_member_l e inj all).mpr m.1) ro seq surj nt rnd data covers read hy'
    (fun i hi W iw => bound W i hi iw) gg hit
  exact ⟨hy,p,gp,((image _ hy _).mp yy p).mp py'⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
