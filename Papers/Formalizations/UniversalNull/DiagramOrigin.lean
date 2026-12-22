import Formalizations.UniversalNull.OriginIndex

/-! Adjoining the one-point code makes the family inhabited. Its top embeds, preserving labels, into every placement of the family. -/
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
variable {θ θ₀ θ₁ Δ Λ Γ Ψ Φ Ω Θ : M.Domain}
variable (oc : M.IsOrdinal c) (sk : M.IsCardinalSuccessor pairs k a)
variable {F₀ F₁ N₀ N₁ R₀ R₁ D₀ D₁ H₀ H₁ h₀ h₁ v₀ v₁ : M.Domain}
variable (col : M.IsSetInjectionFromTo pairs Λ D k)
variable (idx : ∀ i, M.mem i I ↔ Layout_d pairs c u Λ i)
open Forest RandomInput Insertion Samples

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate DiagramOrigin_d / diagramOrigin_m () bound in M using I₀ :=
  ⟪∀ w a k c u Γ P, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isCardinalSuccessor_iff(a,w) →
    Formula.satisfies_isCardinalSuccessor_iff(k,a) → Formula.satisfies_isCardinalSuccessor_iff(c,k) →
    (∀ x, ¬ x ∈ u) → h_sat_l(k,Γ) →
    ∃ W q d E v Ω D, originCode_sat_l(w,a,k,c,u,Γ,W,q,d,E,v) ∧
      (∀ x y, entry_sat_l(x,y,Ω) ↔ entry_sat_l(x,y,P) ∨
        (Formula.satisfies_extensionalEq_iff_eq(x,W) ∧ Formula.satisfies_extensionalEq_iff_eq(y,q))) ∧
      diagrams_sat_l(w,a,k,u,Ω,Γ,D) ∧ d ∈ D ∧ D ⊆ Γ ∧
      ∀ Λ, Formula.satisfies_isInjectionFromTo_iff(Λ,D,k) →
      ∃ i, placed_sat_l(c,u,Λ,i,d,E,E,v,E,v,v,W) ∧
        ∀ j, layout_sat_l(c,u,Λ,j) → ∃ F, liftsTop_sat_l(c,u,Λ,i,j,F)⟫

theoremₛ diagram_origin : DiagramOrigin_d pairs := by
  intro w a k c u Γ P hw sa sk sc empty layer
  obtain_dep ⟨W,q,d,E,v,base⟩ := origin_code Z hw sk empty sa sc layer
  obtain_dep ⟨Ω,read⟩ := adjoin_origin Z P W q
  obtain_dep ⟨D,family⟩ := all_diagrams Z w a k u Ω Γ
  have add := (read W q).mpr (.inr ⟨rfl,rfl⟩)
  refine ⟨W,q,d,E,v,Ω,D,base,read,family,?_,fun x hx => ((family x).mp hx).1,
    fun Λ col => origin_index Z col family empty base add⟩
  obtain_dep ⟨_,_,dh,qe,⟨p,wp,pu⟩,_,_,_,_,tp,ok,fits,_⟩ := base
  exact (family d).mpr ⟨dh,E,E,v,v,W,u,u,tp,ok,⟨p,q,u,wp,pu,qe,add⟩,fits⟩

def diagramOrigin : Sentence := ⟨diagramOrigin_m,diagramOrigin_m_freeClosed⟩

theoremₛ derives_diagramOrigin : Derives ZFC diagramOrigin := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (diagramOrigin_sat_l (kpair_interpretation_l N z.1
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))) z.1 (ZFC.models_zf_l z) (⟨Fin.elim0,f⟩ : Env N 0)).mpr
      (diagram_origin z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
