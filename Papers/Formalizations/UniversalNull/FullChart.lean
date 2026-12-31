import Formalizations.UniversalNull.SelectedEvents
import Formalizations.UniversalNull.PrefixChart
import Formalizations.UniversalNull.ActualTable

/-! An admissible homeomorphism is a chart with empty prefix and full range. -/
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
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (adm : Admissible_d pairs w P h l)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X₁)
open BooleanZF Samples Samples.Mesh Birth
variable {χ π Γ χ₀ : M.Domain}

include Z hw py adm in
theoremₛ full_chart : ∃ n, PrefixChart_d pairs w P n w P h l P h := by
  obtain_dep ⟨n,empty,hn⟩ := hw.1.1
  have fh := adm.1.1
  have fl := adm.1.2.1
  have inv := adm.1.2.2.1
  have self (x) : Prefix.Attach_d pairs w n w x x := by
    refine ⟨fun i hi => (empty i hi).elim,?_⟩
    intro i hi j sum
    rw [ZF.ordinalAddition_empty_left zf pairs empty i ((hw.isOrdinal kp).mem hi) j sum]
  refine ⟨n,hn,fun x => ⟨fun h => ⟨h,(self x).1⟩,And.left⟩,adm,?_,CantorMass.full hw P,
    ⟨⟨fh,?_⟩,?_⟩,?_⟩
  · exact fun x => ⟨fun hx => ⟨hx,fh.2.2 _ hx⟩,And.left⟩
  · exact fun _ _ _ a b => fl.1.2 _ _ _ ((inv _ _).mp a) ((inv _ _).mp b)
  · intro y hy
    obtain_dep ⟨x,hx,yx⟩ := fl.2.2 _ hy
    exact ⟨x,hx,(inv _ _).mpr yx⟩
  intro x y
  constructor
  · intro xy
    have hx := fh.input_mem_of_pairMember xy
    exact ⟨hx,x,hx,self x,xy⟩
  rintro ⟨hx,u,hu,xu,uy⟩
  exact Prefix.unique Z hw py hn hu hx xu (self x) ▸ uy

include Z hw py onto stage part in
theoremₛ full_clopen_column (pr : ent P r Ψ) (hx : M.mem x D) : ent x r V := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm,_⟩ := st
  apply reflect_order Z ba part enum onto hx (cm.2 _ _ pr).2.1
  intro α ga _
  obtain_dep ⟨i,pi,gi⟩ := (reads_clopens Z hw py stage enum onto part ga).1
  exact (cm.2 _ _ pi).2.2.1 _ pr ▸ gi

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
