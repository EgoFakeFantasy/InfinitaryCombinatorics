import Formalizations.UniversalNull.AvailableSection
import Formalizations.UniversalNull.PanelSwap
import Formalizations.UniversalNull.PayDecisions

/-! Choose a base voter below the prescribed condition, then calculate the two random section averages on that same panel. The resulting probe pays every joint digit already decided there. -/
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
variable (na : NamedCharge_d M w B R b D V z a)
    (ta : TruthDigits_d M w B R b a D K X)
    (nv : NamedCharge_d M w B R b K₂ H₂ z v)
    (pass : ∀ U d, ent U d δ → ∀ p, M.mem p B →
      (ChargeAt_d M B R b v U p ↔ ChargeAt_d M B R b a d p))
    (nu : NamedCharge_d M w B R b D₂ V₂ z u)
    (view : SectionView Z stage.1 w b K₂ H₂ z X₂ v u)
variable (pull : NamedCompositeView Z (D := B) (V := R) b a δ v)
    (truth : TruthDigits_d M w B R b u D₂ K U)

include hw onto stage table ta in
theoremₛ section_probe (hp : M.mem p B) :
    ∃ γ σ, Charge_d pairs w K H z γ ∧ Charge_d pairs w D V z σ ∧ SectionIntegral_d pairs w K H z γ X σ ∧
      ∃ U J' I' H' F', State_d pairs K H z U ∧ (∀ Y, M.mem Y K → M.mem p Y → M.mem Y U) ∧
        Panel_d pairs K H z J' F' ∧ Trials_d pairs w J' I' H' ∧ FilterZF.Maximal_d (ℳ := M) I' H' ∧
        (∀ i, M.mem i J' → ent i U F') ∧ (∃ j, M.mem j J') ∧
        PanelValue pairs w B R b K J' F' H' D V z a σ := by
  have st := stage
  obtain_dep ⟨ord,_,_,reg,ba,_⟩ := st
  obtain_dep ⟨W',st,ext⟩ := deciding_voter Z hw ba ord reg hp
  obtain_dep ⟨J',I',H',F',pan,tr,ultra,one,j',hj⟩ := one_voter Z hw st
  obtain_dep ⟨γ,base,lim,_⟩ := panel_charge Z hw ba.toBoolean_d pan tr ultra
  obtain_dep ⟨σ,first,cols'⟩ := table_charge Z enum onto ord hw reg ba ta.1
    (actual_realizations Z stage table) pan tr ultra
  have input : SectionIntegral_d pairs w K H z γ X σ := by
    refine ⟨J',I',H',F',pan,tr,ultra,?_,cols'⟩
    intro y r s yr ls
    obtain rfl := same_limit Z hw tr ultra (lim _ _ yr) ls (fun _ _ => Iff.rfl)
    exact same_digit_value Z (base.2.1 _ _ yr).1
  have actual : PanelValue pairs w B R b K J' F' H' D V z a σ := by
    refine ⟨first,X,ta,?_⟩
    intro d r dr
    obtain_dep ⟨g,read,mean⟩ := cols' _ _ dr
    exact ⟨g,r,read,mean,same_digit_value Z (first.2.1 _ _ dr).1⟩
  exact ⟨γ,σ,base,first,input,W',J',I',H',F',st,ext,pan,tr,ultra,one,⟨j',hj⟩,actual⟩

include hw onto stage table na ta in
theoremₛ single_probe (hp : M.mem p B) :
    ∃ γ σ, Charge_d pairs w K H z γ ∧ Charge_d pairs w D V z σ ∧ SectionIntegral_d pairs w K H z γ X σ ∧
      PaysMarks_d M w X p σ := by
  obtain_dep ⟨γ,σ,base,first,input,_,_,_,_,_,st,ext,_,tr,ultra,one,⟨_,hj⟩,actual⟩ :=
    section_probe Z hw enum onto stage table ta hp
  obtain_dep ⟨ord,hb,top,reg,_⟩ := stage
  exact ⟨γ,σ,base,first,input,pay_decisions Z hw ord reg enum onto hb top na ta st ext tr ultra one hj actual⟩

include hw onto stage stage₂ table table₂ cols na ta nv nu view pull truth in
theoremₛ joint_probe (hp : M.mem p B) :
    ∃ γ σ τ φ, Charge_d pairs w K H z γ ∧
      Charge_d pairs w D V z σ ∧ SectionIntegral_d pairs w K H z γ X σ ∧
      Charge_d pairs w K₂ H₂ z τ ∧ Marginal_d M δ τ σ ∧
      Charge_d pairs w D₂ V₂ z φ ∧ SectionIntegral_d pairs w K₂ H₂ z τ X₂ φ ∧
      PaysMarks_d M w U p φ := by
  have st := stage
  have st₂ := stage₂
  obtain_dep ⟨ord,hb,top,reg,ba,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  obtain_dep ⟨_,_,_,_,alg₂,_⟩ := st₂
  obtain_dep ⟨γ,σ,base,first,input,_,_,_,_,_,st,ext,pan,tr,ultra,one,⟨_,hj⟩,actual⟩ :=
    section_probe Z hw enum onto stage table ta hp
  obtain_dep ⟨τ,cost,co⟩ := restrict_charge Z alg₂.toBoolean_d alg.toBoolean_d cols.1.toBh_d first
  have margin : Marginal_d M δ τ σ := by
    intro x y r s xy xr ys
    obtain rfl := cost.1.choose_spec.2.1.2 _ _ _ xr ((co _ _).mpr ⟨y,xy,ys⟩)
    exact same_digit_value Z (first.2.1 _ _ ys).1
  obtain_dep ⟨φ,second,output⟩ := section_ground Z hw stage₂ table₂ enum onto cost
  refine ⟨γ,σ,τ,φ,base,first,input,cost,margin,second,output,?_⟩
  have rebase := restrict_panel Z hw ba ord reg enum onto hb top na nv pan tr ultra actual
    cost cols.1.toBh_d pull margin
  have final := extend_panel Z hw ba ord reg enum onto hb top nv nu pan tr ultra rebase
    second view output (all_section_cuts Z hw enum onto stage₂ table₂)
  exact pay_decisions Z hw ord reg enum onto hb top nu truth st ext tr ultra one hj final

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
