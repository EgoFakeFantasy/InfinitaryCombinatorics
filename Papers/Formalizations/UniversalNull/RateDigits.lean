import Formalizations.UniversalNull.TestedVotes
import Formalizations.UniversalNull.AcrossBoxes
import Formalizations.UniversalNull.MarginalSquare
import Formalizations.UniversalNull.CommonMasks
import Formalizations.UniversalNull.CoreBridge
import Formalizations.UniversalNull.FactorRate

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
open Forest Insertion RandomInput Samples Samples.Pricing Samples.Average Birth
open YesMetaZFC.SetTheory.InnerModel Samples.Disintegration
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
variable {Λ Δ : M.Domain} (rand : Full_d pairs w P N O)
    (reg : Forest.Regular_d M N O I J z)
    (book : ClosedBook_d M w P Λ) (code : MaskBook_d pairs w P N I Δ)
    {N₁ : Structure.{u}} (Z₁ : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (ei : Function.Injective e) (ef : ∀ x y, N₁.mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    {N₂ : Structure.{u}} (Z₂ : N₂.Models ZFC) (j : N₁.Domain → N₂.Domain)
    (ji : Function.Injective j) (jf : ∀ a y, N₂.mem y (j a) ↔ ∃ x, N₁.mem x a ∧ j x = y)
    (ι : M.Domain → N₂.Domain) (inj : Function.Injective ι)
    (all : ∀ x y, N₂.mem y (ι x) ↔ ∃ a, M.mem a x ∧ ι a = y)
    (comm : ∀ x, j (e x) = ι x)
variable {A' T' P' t₀' s' : N₁.Domain} {A₂' T₂' P₂' t₁' t' : N₂.Domain}
    (nat : N₁.IsOmega (e w)) (old : Full_d (ip Z₁) (e w) P' A' T')
    (nat₂ : N₂.IsOmega (ι w)) (new : Full_d (ip Z₂) (ι w) P₂' A₂' T₂')

    {K₃ H₀ χ₀ χ h₀ h₁ δ₀ L₀ L₁ o₀ o₁ j₀ j₁ F₀ : M.Domain}
    (al : AlignedIntegrals_d (ip Z₂) (ι w) (ι K₃) (ι H₀) (ι o) (ι K) (ι H) (ι z)
      (ι X₀) (ι X₁) (ι L) (ι h))
    (hom : BooleanZF.Bh_d pairs K₀ E₀ o D V z h)
    (alg : BooleanZF.Cba_d pairs K₀ E₀ o)
    (cuts : ∀ x, M.mem x K₀ → ∀ n, M.mem n w → ∃ V, DigitCuts_d pairs w K₃ H₀ o X₀ x n V)
    (columns : ∀ a, M.mem a I → ∃ X Y, ent a X h₀ ∧ ent a Y h₁ ∧ ent X Y h)
    (change : ∀ x y, ent x y h → ∃ X Y, ent x X χ₀ ∧ ent y Y χ ∧ ent X Y h)
    (back : M.IsSetFunctionFromTo pairs δ₀ K₃ Y₀)
    (up : M.IsSetFunctionFromTo pairs δ K Y₁)
    (square : ∀ x y, ent x y L → ∃ p q, ent x p δ₀ ∧ ent y q δ ∧ ent p q m)
    (rates : FactorRate_d (ip Z₁) t₀' s' A' T' P' (e w) (e K₃) (e H₀) (e o) (e K₀) (e E₀)
      (e F₀) (e I) (e J) (e h₀) (e g) (e Λ) (e Δ) (e X₀) (e χ₀) (e Y₀) (e L₀) (e o₀) (e δ₀) (e j₀))
    (rates' : FactorRate_d (ip Z₂) t₁' t' A₂' T₂' P₂' (ι w) (ι K) (ι H) (ι z) (ι D) (ι V)
      (ι F) (ι I) (ι J) (ι h₁) (ι g) (ι Λ) (ι Δ) (ι X₁) (ι χ) (ι Y₁) (ι L₁) (ι o₁) (ι δ) (ι j₁))
    (marg : Marginal_d N₂ (ι m) (j s') t')
    (enum : Nat → N₁.Domain) (surj : Function.Surjective enum)
    (seq : Nat → N₂.Domain) (onto : Function.Surjective seq)
    {Γ₀ : N₁.Domain → Prop} {Γ₁ : N₂.Domain → Prop}
    (gg' : Generic_d N₂ A₂' T₂' A₂' Γ₁)
    (pass : ∀ K' H' L' : N₁.Domain, ∀ K₂' G' : N₂.Domain, Regular_d N₁ A' T' K' H' (e o) →
      ClosedBook_d N₁ (e w) P' L' →
      (∀ a, N₁.mem a K' → ∀ y, Entry_d N₂ (j a) y G' ↔
        CoreImage Z₁ Z₂ j (e w) P' A' L' P₂' A₂' a y) →
      N₂.IsSetFunctionFromTo (ip Z₂) G' (j K') K₂' →
      ∀ X, N₁.mem X K' → ∀ Y, Entry_d N₂ (j X) Y G' →
        (∃ p, Γ₀ p ∧ N₁.mem p X) → ∃ q, Γ₁ q ∧ N₂.mem q Y)

set_option maxHeartbeats 650000 in
include Z hw py rand reg book code Z₁ ei ef Z₂ ji jf inj all comm nat old nat₂ new al hom alg cuts
    columns change back up square rates rates' marg surj onto gg' pass in
theoremₛ rate_digits (xy : ent x y h) :
    ∃ B T B' U, TruthDigits_d N₁ (e w) A' T' P' t₀' (e K₀) B T ∧
      TruthDigits_d N₂ (ι w) A₂' T₂' P₂' t₁' (ι D) B' U ∧
      ∀ n, M.mem n w → ∀ i, M.mem i w → ∀ l, M.mem l w →
        ShownDigit N₁ Γ₀ T (e x) (e n) (e i) → ShownDigit N₂ Γ₁ U (ι y) (ι n) (ι l) →
        (∀ a, M.mem a i → M.mem a l ∨ a = l) ∧ (∀ a, M.mem a l → M.mem a i ∨ a = i) := by
  obtain_dep ⟨_,nt,_,_,B,S,p,ρ,σ,f,u,ro,ba,pay,ri,read,_,cs,ls,left⟩ := rates
  obtain_dep ⟨_,nc,_,_,B',S',p',ρ',τ,g,v,ro',ba',pay',_,read',_,ct,rs,right⟩ := rates'
  have ew := comm w
  obtain_dep ⟨L',mid⟩ := closed_book Z₁ (e w) P'
  obtain_dep ⟨G,inc,_,link,margin⟩ := core_bridge Z₁ Z₂ j ji jf nat old.2.1.1
    (ew.symm ▸ nat₂) (ew.symm ▸ new.2.1.1) old ro ba pay (ew.symm ▸ new) ro' ba' (ew.symm ▸ pay') mid
  obtain_dep ⟨Q,tests,choose⟩ := common_masks Z hw py rand reg book code Z₁ e ei ef Z₂ j ji jf ι inj all
    comm nat old nat₂ new ro' ba' mid ri.1.1 read read' inc.function link
  have agree := marginal_square Z Z₁ e ei ef Z₂ j ji jf ι inj all comm back up square ls rs marg
  have same : ∀ d, N₂.mem d Q → ∃ W r s, N₁.mem W B ∧ Entry_d N₂ (j W) d G ∧
      MaskedMoment_d (ip Z₁) (e w) A' T' P' B S (e o) p t₀' (e x) W r ∧
      MaskedMoment_d (ip Z₂) (ι w) A₂' T₂' P₂' B' S' (ι z) p' t₁' (ι y) d s ∧
      ValueEq_d N₂ (j r) s := by
    intro d hd
    obtain_dep ⟨a,W,ai,wb,aw,ad,wd⟩ := choose _ hd
    obtain_dep ⟨r,s,xr,ys,eq⟩ := across_boxes Z Z₁ e ei ef Z₂ j ji jf ι inj all comm nat nat₂ cs ct
      agree left.1.2.1 right.1.2.1 al left.1.1 right.1.1 hom alg cuts columns change xy ai
    exact ⟨W,r,s,wb,wd,changed_moment Z₁ left aw xr,changed_moment Z₂ right ad ys,eq⟩
  obtain_dep ⟨T,tab,dt⟩ := state_digits Z₁ old.2.2.1 old.2.1.2.1 old.2.2.2.2 ro nt
  have ta := force_digits Z₁ old.2.2.1 old.2.1.2.1 old.2.2.2.2 enum surj tab dt nt
  have hx := (image_member_l e ei ef).mpr (hom.function.input_mem_of_pairMember xy)
  have hy := (image_member_l ι inj all).mpr (hom.function.output_mem_of_pairMember xy)
  have live := pass B S L' B' G ro mid link inc.function
  obtain_dep ⟨U,tb,votes⟩ := tested_votes Z₁ nat Z₂ j ji jf old.2.2.1 old.2.1.2.1 old.2.2.2.2 ro ba
    nt ta seq onto (ew.symm ▸ nat₂) pay.1 hx (ew.symm ▸ pay'.1) inc margin enum surj new.2.2.1
    new.2.1.2.1 new.2.2.2.2 ro' ba' (ew.symm ▸ nc) hy (ew.symm ▸ pay'.2.1) tests
    (ew.symm ▸ same) gg' live
  refine ⟨B,T,B',U,ta,ew ▸ tb,?_⟩
  intro n hn i hi l hl first second
  have im {a b} : N₁.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have cmp := votes _ (im.mpr hn) _ (im.mpr hi) _ (im.mpr hl) first
  rw [comm,comm] at cmp
  have close := cmp second
  exact ⟨fun _ h => (close.1 _ (im.mpr h)).imp im.mp (fun t => ei t),
    fun _ h => (close.2 _ (im.mpr h)).imp im.mp (fun t => ei t)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
