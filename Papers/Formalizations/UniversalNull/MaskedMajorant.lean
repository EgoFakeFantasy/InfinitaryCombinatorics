import Formalizations.UniversalNull.DominatedMaskHit
import Formalizations.UniversalNull.LayerMajorant
import Formalizations.UniversalNull.LayerCorners

/-! Pass the section estimate through a common mask on both sides. The inequality now concerns actual masked moments in the forcing extension. -/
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
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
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
local_alias "ex" => extB Γ
local_alias "inp" => ip zz
local_alias "arr" => Entry_d (ex)
local_alias "im" => image_member_l e inj all
local_alias "ed" => image_entry_iff_l e inj all (KP.exists_pair kp) zz.1
variable {F₁ : M.Domain} {A' T' P' K' H' g' G' ρ' u' v' y' W' : (ex).Domain}
    (pay : CellPrice_d inp (e w) P' A' K' H' (e z) g')
    (input : ChangedInput_d inp (e w) (e K₀) (e H₀) (e z) τ' (e X₁) A' T' P' K' H'
      (e D₀) (e V₀) (e F₁) (e h₁) ρ' g' f' u' (e χ) v')
    (ev : Bh_d inp (e D) (e V) (e z) K' H' (e z) G')
    (mg : Marginal_d (ex) G' a₁' g')
    (onmask : ∀ i r, ent i r h₀ → ∀ W', arr (e i) W' ρ' → arr (e r) W' G')

include hw py onto basis lo lower root left right path₀ path₁ ha ns truth gs chk inj all vσ co ct
    na ta va pay input ev mg onmask in
theoremₛ masked_majorant (xy : ent x y l₁) (xv : ent x v l₀) (ay : ent a a' j₀)
    (m : Meet_d pairs D₀ V₀ v a' d) (dd : ent d d χ) (yy : arr (e y) y' G')
    (i' : (ex).Domain) (hi : (ex).mem i' (e I₀)) (iw : arr i' W' ρ') :
    ∃ r s c, MaskedMoment_d inp (e w) A' T' P' K' H' (e z) g' v' (e d) W' r ∧
      Meet_d inp K' H' W' y' c ∧ arr c s g' ∧ ValueLE_d (ex) r s := by
  obtain_dep ⟨i,hi₀,rfl⟩ := (all _ _).mp hi
  obtain_dep ⟨c,r,s,t,l,k,ir,is',ct',cl,yt,dk,lk⟩ :=
    layer_corners Z hw py enum onto basis lo lower root left right path₀ path₁ xy xv m hi₀
  obtain_dep ⟨t',ht',tt⟩ := ev.function.2.2 _ ((im).mpr yt.1)
  obtain_dep ⟨u,_,tu⟩ := pay.1.1.choose_spec.2.2.2 _ ht'
  obtain_dep ⟨v,_,kv⟩ := input.1.1.1.choose_spec.2.2.2 _ ((im).mpr dk.1)
  have mom := changed_moment zz input iw (x := e d)
    ⟨e d,e s,e k,(ed _ _ _).mp dd,(ed _ _ _).mp is',checked_meet Z zz e inj all dk,kv⟩
  have meet := ev.meet _ _ _ _ _ _ yy (onmask _ _ ir _ iw) tt (checked_meet Z zz e inj all yt)
  refine ⟨v,u,t',mom,meet_comm_d inp meet,tu,?_⟩
  have ca := read_charge Z (part_order Z lo.1 (fun _ h => h) lo.2.1.1) gs
    lo.2.1.2.2.1 lo.2.1.2.2.2 e chk na va
  obtain_dep ⟨b',_,tb⟩ := ca.1.choose_spec.2.2.2 _ ((im).mpr yt.1)
  have le := layer_majorant Z hw py enum onto basis lo lower root left right path₀ path₁ ha ns truth
    gs e chk inj all zz vσ co ct input.1.2.1 na ta va ct' cl ay lk tb kv
  have nat := image_omega_kp_l e inj all zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
  exact value_trans zz (input.1.1.2.1 _ _ kv).1 (ca.2.1 _ _ tb).1 (pay.1.2.1 _ _ tu).1 le
    (mg _ _ _ _ tt tb tu).1 nat

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
