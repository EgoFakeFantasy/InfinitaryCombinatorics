import Formalizations.UniversalNull.FlatOccurrence
import Formalizations.UniversalNull.SectionMap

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
open Forest Insertion BooleanZF
variable {Φ Ψ Λ : M.Domain} {Ω : M.Domain → Prop}
    (od : Cond_order_d M B R B) (gen : Generic_d M B R B Ω)
    (gb : Ω b)
    (step : Two_step_d M B R B b A T W C S) (oc : Cond_order_d M C S C)
local_alias "firstM" => extension_l M zf B R B Ω
variable (ι : M.Domain → (firstM).Domain)
    (chk : ∀ x s, Check_d M b x s → Qval_d M B R B Ω s (ι x))
    {Q' L' P' : (firstM).Domain}
    (va : Qval_d M B R B Ω A Q') (vt : Qval_d M B R B Ω T L')
    (ord : Cond_order_d firstM Q' L' Q')
    {Ξ : (firstM).Domain → Prop} (gg : Generic_d firstM Q' L' Q' Ξ)
local_alias "twoM" => extension_l firstM (preserves_zf_l od zf gen) Q' L' Q' Ξ
local_alias "both" => Compose_generic_d M B R B C Ω Ξ
local_alias "jointM" => extension_l M zf C S C both
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (vals : FactorValue Z B R b A T t Ω ι Q' L' P')
local_alias "input" => InputFilter Z B R D Ω Ξ
local_alias "outM" => extension_l M zf I J I input
local_alias "pform" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
open Samples Samples.Pricing Samples.Disintegration
local_alias "ez" => preserves_zfc_l od Z gen
local_alias "jointord" => (full_stage_order Z stage part).1
variable (flat : FlatStage_d pairs B R C S D V z I J s u)
    {v' : (firstM).Domain} (sv : Qval_d M B R B Ω s v')
    (nt : NamedCharge_d firstM (ι w) Q' L' P' (ι Y) (ι L) (ι o) v')

variable (nu : NamedCharge_d M w I J C Y L o u) (partRead : PartRead Z w I J C u Y D U)
    {B' T₁' : (firstM).Domain} (truth : TruthDigits_d firstM (ι w) Q' L' P' v' (ι Y) B' T₁')
    (hx : M.mem x Y) (hn : M.mem n w) (hi : M.mem i w)
open YesMetaZFC.SetTheory.InnerModel
variable {S' z' X' G' : (firstM).Domain}
    (reg' : Forest.Regular_d firstM Q' L' B' S' z')
    (image : ∀ s, (firstM).mem s X' ↔ Prefix.InFiber M Z B R Ω X s)

include hw py od gen gb stage part onto vals flat sv nt nu partRead truth hx hn hi reg' image in
theoremₛ flat_event (mx : Mark_d M U x n i X) :
    Mark_d firstM T₁' (ι x) (ι n) (ι i) X' := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,step',big,_,_,_,_,_,_,reg,_⟩ := st
  obtain_dep ⟨_,_,rnd⟩ := factor_random Z hw py gen gb stage ι vals
  have second := rnd.2.2.1
  have im {p q} : (firstM).mem (ι p) (ι q) ↔ M.mem p q :=
    image_member_l ι vals.2.1 vals.2.2.1
  obtain_dep ⟨Y',hy,my,_⟩ := truth.1 _ (im.mpr hx) _ (im.mpr hn) _ (im.mpr hi)
  obtain_dep ⟨seq,surj⟩ := extension_countable_l zf (B := B) (R := R) (z := B) (G := Ω) enum onto
  have hx' := mark_mem partRead.1 hx hn hi mx
  have ox := RandomInput.section_open Z od step' big reg gen vals.2.2.2.1 vals.2.2.2.2.1 gb second hx' image
  have oy := (reg'.1 _).mp hy
  have same Ξ (gg : Generic_d firstM Q' L' Q' Ξ) :
      (∃ p, Ξ p ∧ (firstM).mem p X') ↔ ∃ q, Ξ q ∧ (firstM).mem q Y' := by
    refine Iff.trans ?_ (flat_occurrence Z hw py od gen gb ι gg stage part vals flat sv nt nu
      partRead truth hx hn hi mx my)
    exact ⟨fun ⟨p,gp,px⟩ => ⟨hx',p,gp,(image p).mp px⟩,fun ⟨_,p,gp,h⟩ =>
      ⟨p,gp,(image p).mpr h⟩⟩
  have eq := (ez).1.eq_of_same_members _ _ fun p =>
    Iff.intro (open_test_le second seq surj ox oy (fun _ gg => (same _ gg).mp) p)
      (open_test_le second seq surj oy ox (fun _ gg => (same _ gg).mpr) p)
  exact eq.symm ▸ my

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
