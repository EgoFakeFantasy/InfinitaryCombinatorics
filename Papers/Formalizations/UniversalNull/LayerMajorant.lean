import Formalizations.UniversalNull.LayerPathTests
import Formalizations.UniversalNull.BandMajorant

/-! The integral on the masked left path is bounded by the section price on the right path. For each precision the common mark supplies the exceptional event. -/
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

include hw py onto basis lo lower root left right path₀ path₁ ha ns truth gs chk inj all vσ co ct int na ta va in
theoremₛ layer_majorant (xy : ent x y l₁) (xv : ent x v l₀) (ay : ent a a' j₀)
    (m : Meet_d pairs D₀ V₀ v a' d) (yr : Entry_d (extB Γ) (e y) r' a₁')
    (dt : Entry_d (extB Γ) (e d) t' f') : ValueLE_d (extB Γ) t' r' := by
  have dg := (layer_path_tests Z hw py enum onto basis lower root left path₀).1
  have fst := lower
  obtain_dep ⟨src,pos,_,_,_,_,_,_,_,_,_,_,st,cols,_,_,_,tab⟩ := fst
  have bk := st.2.2.2.2.1
  have reg := st.2.2.2.1
  have ord := part_order Z lo.1 (fun _ h => h) lo.2.1.1
  have op := part_order Z root.1 (fun _ h => h) root.2.1.1
  have hb := lo.2.1.2.2.1
  have top := lo.2.1.2.2.2
  have nat := image_omega_kp_l e inj all zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
  have ca := read_charge Z ord gs hb top e chk na va
  obtain_dep ⟨M₀,ma,my⟩ := (cols.2.2.2.1 _ _).mp ay
  have hy := cols.1.function.input_mem_of_pairMember ma
  obtain_dep ⟨N₀,neg⟩ := bk.imp _ _ hy bk.bot_mem
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) zz.1
  have ff : (extB Γ).IsSetFunctionFromTo (ip zz) (e δ₀) (e K₀) (e Y) :=
    image_function_l e inj all cols.1.function
  refine checked_majorant Z hw zz e inj all nat reg bk ct int hy neg (ca.2.1 _ _ yr).1 dt ?_
  intro n hn k hk nk
  have yb := path₁.1.function.output_mem_of_pairMember xy
  obtain_dep ⟨W,_,nw,_⟩ := ta.1 _ yb _ hn _ hk
  have hit := (read_true_digit Z ord gs hb top ta e chk inj all va yb hn hk nw).mp ⟨r',yr,nk⟩
  obtain_dep ⟨l,O,i,j,hl,lk,ok,io,ij,gj,gap⟩ :=
    layer_selected_mark Z hw py enum onto basis lo root right path₁ xy hn hk nw gs hit
  obtain_dep ⟨b',hb',ib⟩ := left.2.1.2.2 _ (right.2.1.input_mem_of_pairMember ij)
  obtain_dep ⟨U,rep,ub⟩ := cols.2.2.2.2.1 b' hb'
  have hu := cols.1.function.input_mem_of_pairMember ub
  obtain_dep ⟨T',nu⟩ := bk.imp _ _ hu bk.bot_mem
  obtain_dep ⟨E',rem⟩ := bk.meet _ _ hy nu.1
  have common := root
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,middle,_⟩ := common
  have loc := digit_on_principal Z src pos.1 middle.2.2.2.1 left.1 left.2 dg xv hn hl lk ok io ib rep
  refine ⟨l,U,T',E',hl,gap,hu,nu,rem,?_,masked_band Z st tab enum onto
    (path₀.1.function.output_mem_of_pairMember xv) my m neg hn hu loc⟩
  obtain_dep ⟨c,_,tc⟩ := cols.1.function.2.2 _ nu.1
  obtain_dep ⟨r,_,er⟩ := cols.1.function.2.2 _ rem.1
  have off := truth_cell_off Z hw ord src hb top enum onto ns ha pos.1 left.1 left.2
    right.1 right.2 op truth ib ij (cols.1.neg _ _ _ _ ub tc nu)
    (cols.1.meet _ _ _ _ _ _ ma tc er rem) gs gj e chk vσ
  rintro ⟨s,es,paid⟩
  obtain_dep ⟨a,ea,as'⟩ := (co _ _).mp es
  exact off ⟨s,(ff.1.2 _ _ _ ea ((edge _ _ _).mp er)) ▸ as',paid⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
