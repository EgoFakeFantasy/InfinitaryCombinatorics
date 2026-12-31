import Formalizations.UniversalNull.SectionEvaluation
import Formalizations.UniversalNull.SwitchExpectation
import Formalizations.UniversalNull.FlatEvent

/-! The conditional masked moment is the section expectation of the same scalar on the completed two-step forcing. -/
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
    (av : Qval_d M B R B Ω a a')
    (ro : Forest.Regular_d Ext A' T' K' H' z')
    (ba : BooleanZF.Cba_d tar K' H' z')
    (data : CellPrice_d tar (ι w) P' A' K' H' z' g')
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (part : PositivePart_d M D V z I J)
    (flat : FlatStage_d pairs B R C S D V z I J s u)
    {v' W' r' : (Ext).Domain} (sv : Qval_d M B R B Ω s v')
    (nt : NamedCharge_d Ext (ι w) A' T' P' (ι Y) (ι L) (ι o) v')
    (nu : NamedCharge_d M w I J C Y L o u)
    (partRead : PartRead Z w I J C u Y D U)
    (hx : M.mem x Y) (wh : M.mem d D)
    (sw : SwitchedTable_d pairs w Y D V z d U X₀)
    (image : ∀ q, (Ext).mem q W' ↔ hit d q)
    (mom : MaskedMoment_d tar (ι w) A' T' P' K' H' z' g' v' (ι x) W' r')

include hw py gen gb stage table na ta vals av ro ba data onto part flat sv nt nu partRead hx wh
    sw image mom in
theoremₛ flat_moment :
    Expected_d tar (ι w) (ι D) (ι V) (ι z) a' (ι X₀) (ι x) r' := by
  obtain_dep ⟨G,inc,read,margin⟩ := section_evaluation Z hw py gen gb stage table na ta ι vals av ro ba data
  obtain_dep ⟨_,nat,rnd⟩ := factor_random Z hw py gen gb stage ι vals
  have st := stage
  obtain_dep ⟨od,hb,top,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  obtain_dep ⟨seq,surj⟩ := extension_countable_l zf (B := B) (R := R) (z := B) (G := Ω) enum onto
  have chk := vals.1
  have inj := vals.2.1
  have full := vals.2.2.1
  have main := rnd.2.2.1
  have roof := rnd.2.2.2.2
  have hp := rnd.2.1.2.1
  obtain_dep ⟨T',tab,digits⟩ := state_digits ez main hp roof ro nt
  have truth := force_digits ez main hp roof seq surj tab digits nt
  have own := read_charge Z od gen hb top ι chk na av
  have old := (boolean_iff ez).mp (transfer_finite_boolean Z ez ι inj full alg)
  have checked := checked_mark_table Z ez ι inj full partRead.1
  have masked := checked_switch Z hw ez ι inj full alg wh partRead.1 sw
  refine switch_expectation ez nat main ro seq surj hp roof ba nt truth old inc checked
    ((image_member_l ι inj full).mpr hx) ?_ own data.1 margin ((read _ wh _).mpr image) masked mom
  intro n hn k hk X Y mx xy
  obtain_dep ⟨n,hn₀,rfl⟩ := (full _ _).mp hn
  obtain_dep ⟨k,hk₀,rfl⟩ := (full _ _).mp hk
  obtain_dep ⟨X,mx₀,rfl⟩ := (checked_mark Z ez ι inj full).mp mx
  have fibre := (read _ (mark_mem partRead.1 hx hn₀ hk₀ mx₀) _).mp xy
  exact flat_event Z hw py od gen gb ι stage part enum onto vals flat sv nt nu partRead truth
    hx hn₀ hk₀ ro fibre mx₀

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
