import Formalizations.UniversalNull.LowFactor
import Formalizations.UniversalNull.PrefixIndex
import Formalizations.UniversalNull.LayoutLift

/-! The labelled truncation theorem. Admission of a truncated unlabelled body is used only when taking its index. -/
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

section
variable (I₀ : kpair_convention_l.Interpretation M)

set_predicate FactorsAt_d / factorsAt_m (c u Λ α r h f g A T B S z Φ) in M using I₀ :=
  ⟪∀ i e Y η s G V l U C R t Ψ, placed_sat_l(c,u,Λ,i,e,Y,η,s,G,V,l,U) →
    Y ⊆ α → taggedTop_sat_l(G,V,C,R,z,t) → BooleanZF.cbh_sat_l(C,R,z,A,T,z,Ψ) →
    (∀ x y p, entry_sat_l(x,p,Ψ) → entry_sat_l(y,p,Ψ) → Formula.satisfies_extensionalEq_iff_eq(x,y)) →
    keepsTags_sat_l(s,l,t,r,h,f,Ψ) → ∃ Θ, BooleanZF.cbh_sat_l(C,R,z,B,S,z,Θ) ∧
      (∀ x y p, entry_sat_l(x,p,Θ) → entry_sat_l(y,p,Θ) → Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
      keepsTags_sat_l(s,l,t,r,h,g,Θ) ∧ composite_sat_l(Θ,Φ,Ψ)⟫

set_predicate Truncation_d / truncation_m () bound in M using I₀ :=
  ⟪∀ w a k c u Γ Ω D Λ, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isRegularCardinal_iff(k) → w ∈ k → h_sat_l(k,Γ) →
    diagrams_sat_l(w,a,k,u,Ω,Γ,D) → Formula.satisfies_isInjectionFromTo_iff(Λ,D,k) →
    ∀ i d X θ r E v h W I L m α, placed_sat_l(c,u,Λ,i,d,X,θ,r,E,v,h,W) →
      diagramBody_sat_l(Ω,W,E,v,I,L) → m ∈ I → entry_sat_l(α,m,r) →
    ∀ A T z f σ B S Φ, BooleanZF.cba_sat_l(A,T,z) → taggedTop_sat_l(E,v,A,T,z,f) →
      probability_sat_l(w,A,T,z,σ) → BooleanZF.cba_sat_l(B,S,z) → BooleanZF.cbh_sat_l(B,S,z,A,T,z,Φ) →
      (∀ x y p, entry_sat_l(x,p,Φ) → entry_sat_l(y,p,Φ) → Formula.satisfies_extensionalEq_iff_eq(x,y)) →
      (∀ p x, entry_sat_l(p,x,f) → (entry_sat_l(m,p,L) ↔ ∃ y, entry_sat_l(y,x,Φ))) →
    ∀ t ∈ Γ, ∃ J F g W₀ b, (∀ j, j ∈ J ↔ j ∈ I ∧ j ∈ m) ∧
      (∀ p, p ∈ F ↔ p ∈ E ∧ entry_sat_l(m,p,L)) ∧ W₀ ∈ Γ ∧ kpair_sat_l(W₀,J,b) ∧ kpair_sat_l(b,L,t) ∧
      taggedTop_sat_l(F,v,B,S,z,g) ∧ printable_sat_l(w,a,k,θ,F,v,h) ∧ fitsMarks_sat_l(u,θ,F,v,h,J,L) ∧
      keepsTags_sat_l(r,h,g,r,h,f,Φ) ∧ FactorsAt_d(c,u,Λ,α,r,h,f,g,A,T,B,S,z,Φ) ∧
      (diagramBody_sat_l(Ω,W₀,F,v,J,L) → ∃ j e, placed_sat_l(c,u,Λ,j,e,X,θ,r,F,v,h,W₀) ∧
        liftsTop_sat_l(c,u,Λ,j,i,Φ))⟫
end

theoremₛ truncate_at : Truncation_d pairs := by
  intro w a k c u Γ Ω D Λ hw reg wk layer family col i d X θ r E v h W I L m α
    pl body hm am A T z f σ B S Φ alg num price base hom inj image t th
  obtain_dep ⟨_,_,db⟩ := pl.1
  obtain_dep ⟨dh,ok,I',L',body',fits⟩ :=
    decorated_template Z family (col.1.input_mem_of_pairMember db) pl.2.2.2.1
  obtain ⟨rfl,rfl⟩ := body_unique body body'
  obtain_dep ⟨J,F,initial,thin⟩ := prefix_domains Z I m E L
  obtain_dep ⟨g,sub,law⟩ := cut_serial Z base alg hom inj num thin image
  obtain ⟨small,marks⟩ := cut_printing Z base alg hom inj num thin image ok fits initial price sub
  have wh := (template_components Z layer pl.2.2.2.1 dh).2.2
  obtain_dep ⟨W₀,b,bh,wb,bl⟩ := prefix_payload Z hw initial reg wk layer body wh th
  have keep := (cut_tags Z hom law r h).1
  refine ⟨J,F,g,W₀,b,initial,thin,bh,wb,bl,sub,small,marks,keep,?_,?_⟩
  · intro j e Y η s G V l U C R t Ψ src low read incl one retain
    have good := printed Z col (diagrams_printable Z family) src
    exact tag_factor Z base alg hom inj num image fits law pl.2.2.2.2 hm am src good read
      incl one retain low
  intro valid
  obtain_dep ⟨j,e,left⟩ := prefix_index Z hw col thin reg wk layer family pl bh valid small marks
  exact ⟨j,e,left,B,S,z,g,r,h,A,T,z,f,r,h,⟨base,e,X,θ,F,v,W₀,left,sub⟩,
    ⟨alg,d,X,θ,E,v,W,pl,num⟩,hom,inj,keep⟩

def truncation : Sentence := ⟨truncation_m,truncation_m_freeClosed⟩

theoremₛ derives_truncation : Derives ZFC truncation := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  exact fun f => (truncation_sat_l (kpair_interpretation_l N z.1
    (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))) z.1 (⟨Fin.elim0,f⟩ : Env N 0)).mpr
      (truncate_at z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
