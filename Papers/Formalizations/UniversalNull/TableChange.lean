import Formalizations.UniversalNull.ChangeColumns
import Formalizations.UniversalNull.CellChart
import Formalizations.UniversalNull.InputChange

/-! Choose the table chart before the base or the random stage. Every such stage realizes the same chart, fixes the old complete algebra and detects its exact kernel. The cell chart uses the unaltered fair tail. -/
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
open Forest Insertion Samples
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
open Prefix
variable (part₂ : PositivePart_d M D₂ V₂ z I₂ J₂)
open Support Compression
variable {Γ₀ Γ₁ Γ₂ : M.Domain}
variable {π : M.Domain}
variable {Ω Ω₀ Ω₁ Ω₂ Ω₃ Γ G₀ G₁ G₂ : M.Domain}
variable (adm : Admissible_d pairs w P h l)
variable {χ A' : M.Domain} (chart : PrefixChart_d pairs w P n a U h l A' g) (ha : M.mem a P)

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate RealizesChange_d / realizesChange_m (w P A' g) in M using Λ :=
  ⟪(∀ Y, CantorMass.clopen_sat_l(w,P,Y) → ∃ X, pre_sat_l(P,g,Y,X) ∧ CantorMass.clopen_sat_l(w,P,X)) ∧
    ∀ B R b K H z A T t W C S c f D V F E k Ψ Φ I J, booleanStage_sat_l(B,R) →
      randomStage_sat_l(w,P,B,R,b,K,H,z,A,T,t,W,C,S,c,f,D,V,F,E,k,Ψ,Φ) →
      positivePart_sat_l(D,V,z,I,J) → ∃ r χ, entry_sat_l(A',r,Ψ) ∧
        inputChange_sat_l(P,D,V,z,Φ,Ψ,g,r,χ) ∧
        ∀ x y, entry_sat_l(x,y,F) → entry_sat_l(y,y,χ)⟫

set_predicate TableChange_d / tableChange_m () bound in M using Λ :=
  ⟪∀ w P, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isPowerSet_iff(P,w) →
    (∀ X F E O, Formula.satisfies_isCartesianProduct_iff(X,w,P) → Prefix.family_sat_l(w,P,X,F) →
      finite_sat_l(w,E) → Prefix.cellRow_sat_l(w,P,E,O) →
      ∃ A g, tableChart_sat_l(w,P,F,O,A,g) ∧ RealizesChange_d(w,P,A,g)) ∧
    ∀ A, Prefix.keyCell_sat_l(w,P,A) → ∃ n a l g, a ∈ P ∧ prefixChart_sat_l(w,P,n,a,A,l,l,A,g) ∧
      (∀ x y, entry_sat_l(x,y,g) ↔ x ∈ P ∧ y ∈ P ∧ Prefix.attach_sat_l(w,n,a,x,y)) ∧
      RealizesChange_d(w,P,A,g)⟫
end

include hw py onto chart ha in
theoremₛ realizes_change : RealizesChange_d pairs w P A' g := by
  constructor
  · intro Y cy
    have ch := chart
    obtain_dep ⟨hn,_,adm,_,_,_,_⟩ := ch
    obtain_dep ⟨X,pre⟩ := pre_exists Z P g Y
    obtain_dep ⟨Q,ph⟩ := pre_exists Z P h Y
    exact ⟨X,pre,Prefix.pull_clopen Z hw py hn (chart_pre Z chart pre ph)
      (pre_clopen Z adm.1.1 adm.1.2.2.2.1 cy ph)⟩
  intro B R b K H z A T t W C S c f D V F E k Ψ Φ I J bs stage part
  obtain_dep ⟨r,χ,ar,change⟩ := input_change Z hw py enum onto bs stage part chart ha
  exact ⟨r,χ,ar,change,fun _ _ => change_columns Z stage change.1 change.2.1⟩

theoremₛ table_change (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    TableChange_d pairs := by
  intro w P hw py
  constructor
  · intro X F E O cart fam small row
    obtain_dep ⟨A,g,tc⟩ := table_chart Z hw py small cart fam row
    refine ⟨A,g,tc,?_⟩
    obtain_dep ⟨_,_,_,_,_,_,_,_,chart⟩ := tc
    exact realizes_change Z hw py enum onto chart ((py _).mpr (fun _ h => h))
  intro A cell
  obtain_dep ⟨n,a,l,g,ha,chart,read⟩ := cell_chart Z hw py cell
  exact ⟨n,a,l,g,ha,chart,read,realizes_change Z hw py enum onto chart ha⟩

def tableChange : Sentence := ⟨tableChange_m,tableChange_m_freeClosed⟩

theoremₛ derives_tableChange : Derives ZFC tableChange := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (tableChange_sat_l (kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP
    (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) η).mpr (table_change z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
