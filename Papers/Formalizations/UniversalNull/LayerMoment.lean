import Formalizations.UniversalNull.PositiveMoment
import Formalizations.UniversalNull.PullDigits

/-! The base part of a rectangular mask selects either its random section or the empty event. -/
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

open Samples Samples.Average Samples.Disintegration Birth BooleanZF
open YesMetaZFC.SetTheory.InnerModel
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω) (gb : Ω b)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (na : NamedCharge_d M w B R b D V z a)
    (ta : TruthDigits_d M w B R b a D K X)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l (stage.1) Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable (ι : M.Domain → (Ext).Domain)
    {A' T' P' a' K' H' z' g' : (Ext).Domain}
    (vals : FactorValue Z B R b A T t Ω ι A' T' P')

    {I₀ J₀ h₀ z₀ : M.Domain}
    (basis : CellBasis_d pairs w P N O I₀ J₀ z₀ g Λ Δ)
    (cols : MaskColumn_d pairs w P N I₀ Λ B R b t C S D h₀)

    {D₀ H₀ δ₀ F₀ h₁ χ j₀ x₁ : M.Domain}
    (ns : NamedCharge_d M w B R b Y L o σ)
    (avg : ForwardAverage_d M w B R b Y L o K₀ H₀ z₀ D₀ V₀ z₀ δ₀ X₁ σ v)
    (cuts : ∀ x, M.mem x D₀ → ∀ n, M.mem n w → ∃ J, DigitCuts_d pairs w K₀ H₀ z₀ X₁ x n J)
    {σ' v₀' s' v' : (Ext).Domain}
    (av : Qval_d M B R B Ω a a')
    (pv : Charge_d tar (ι w) (ι D₀) (ι V₀) (ι z₀) v₀')
    (vσ : Qval_d M B R B Ω σ σ') (vv : Qval_d M B R B Ω v v₀')
    (sv : Qval_d M B R B Ω s v')
    (rates : FactorRate_d tar v' σ' A' T' P' (ι w) (ι K₀) (ι H₀) (ι z₀) (ι D₀) (ι V₀)
      (ι F₀) (ι I₀) (ι J₀) (ι h₁) (ι g) (ι Λ) (ι Δ) (ι X₁) (ι χ) (ι Y) (ι L) (ι o) (ι δ₀) (ι j₀))
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (part : PositivePart_d M D V z I J)
    (flat : FlatStage_d pairs B R C S D V z I J s u)
    (nu : NamedCharge_d M w I J C D₀ V₀ z₀ u)
    (partRead : PartRead Z w I J C u D₀ D U)
    (hx : M.mem x D₀)
    (sw : SwitchedTable_d pairs w D₀ D V z d U X₀)
variable {Q₀ Q₂ : M.Domain}
    (alg : Cba_d pairs D₀ V₀ z₀) (zx : ent z₀ z h₀) (zy : ent z₀ z₀ h₁)
    (ix : ent i X₂ h₀) (iy : ent i Y₂ h₁) (xv : ent x x₁ χ) (x₁d : M.mem x₁ D₀)
    (mt : Meet_d pairs D₀ V₀ x₁ Y₂ d₁)
    (xx : M.mem X₂ D) (yb : M.mem Y₁ K) (yy : ent Y₁ y F) (md : Meet_d pairs D V X₂ y d)
    (tv : TruthDigits_d M w B R b v D₀ K Q₀)
    (sq : SwitchedTable_d pairs w D₀ K H z Y₁ Q₀ Q₂)

set_option maxHeartbeats 950000 in
include hw py gen gb stage table na ta vals basis cols ns avg cuts av pv vσ vv sv rates onto part flat nu
    partRead hx sw alg zx zy ix iy xv x₁d mt xx yb yy md tv sq in
theoremₛ layer_moment :
    ∃ r, Expected_d tar (ι w) (ι D) (ι V) (ι z) a' (ι X₀) (ι x) r ∧
      ∀ n, M.mem n w → ∀ k, M.mem k w → ∀ Z₁, Mark_d M Q₂ d₁ n k Z₁ →
        (∃ p, Ω p ∧ M.mem p Z₁) → Entry_d Ext (ι n) (ι k) r := by
  classical
  have st := stage
  obtain_dep ⟨od,hb,top,base,bk,_,_,_,_,_,_,_,_,_,_,reg,_⟩ := st
  have chk := vals.1
  have inj := vals.2.1
  have full := vals.2.2.1
  have step := mask_with_base Z gen gb stage ι vals xx yy md
  have tests : ∀ n, M.mem n w → ∀ k, M.mem k w → ∀ Z₁, Mark_d M Q₂ d₁ n k Z₁ →
      (∃ p, Ω p ∧ M.mem p Z₁) →
      ((∃ p, Ω p ∧ M.mem p Y₁) → ∃ r, Entry_d Ext (ι d₁) r v₀' ∧ Entry_d Ext (ι n) (ι k) r) ∧
      (¬ (∃ p, Ω p ∧ M.mem p Y₁) → ∀ i, ¬ M.mem i k) := by
    intro n hn k hk T mark seen
    obtain_dep ⟨U,uk,mu,_⟩ := tv.1 _ mt.1 _ hn _ hk
    have rs := switch_generic Z hw bk yb base uk gen (sq.2 _ mt.1 _ hn _ hk _ _ mu mark) seen
    exact ⟨fun hy => (read_true_digit Z od gen hb top tv ι chk inj full vv mt.1 hn hk mu).mpr (rs.1 hy),rs.2⟩
  by_cases yes : ∃ p, Ω p ∧ M.mem p Y₁
  · obtain_dep ⟨r,_,dr⟩ := pv.1.choose_spec.2.2.2 _ ((image_member_l ι inj full).mpr mt.1)
    have eq : ∀ q, hit d q ↔ hit X₂ q :=
      fun q => (step q).trans ⟨And.left,fun h => ⟨h,yes⟩⟩
    refine ⟨r,positive_moment Z hw py gen gb stage table na ta ι vals basis cols ns avg cuts av pv vσ vv sv rates
      enum onto part flat nu partRead hx md.1 sw ix iy xv mt eq dr,?_⟩
    intro n hn k hk T mark seen
    obtain_dep ⟨s,ds,nk⟩ := (tests _ hn _ hk _ mark seen).1 yes
    exact pv.1.choose_spec.2.1.2 _ _ _ ds dr ▸ nk
  · obtain_dep ⟨r,_,zr⟩ := pv.1.choose_spec.2.2.2 _ ((image_member_l ι inj full).mpr alg.bot_mem)
    have eq : ∀ q, hit d q ↔ hit z q := fun q =>
      iff_of_false (fun h => yes ((step q).mp h).2) (fun ⟨x,_,_,xz,_⟩ => reg.2.1 x xz)
    have zm := meet_comm_d pairs (meet_of_le_l pairs alg.order alg.bot_mem x₁d (alg.bot_le _ x₁d))
    refine ⟨r,positive_moment Z hw py gen gb stage table na ta ι vals basis cols ns avg cuts av pv vσ vv sv rates
      enum onto part flat nu partRead hx md.1 sw zx zy xv zm eq zr,?_⟩
    intro n hn k hk T mark seen
    have no : ¬ NonzeroValue_d Ext r := fun ⟨p,l,pl,i,il⟩ =>
      (pv.2.1 _ _ zr).2.1 rfl _ _ pl _ il
    apply (zero_entry ez (pv.2.1 _ _ zr).1 no ((image_member_l ι inj full).mpr hn)).mpr
    intro i hi
    obtain_dep ⟨i,hi,_⟩ := (full _ _).mp hi
    exact (tests _ hn _ hk _ mark seen).2 yes _ hi

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
