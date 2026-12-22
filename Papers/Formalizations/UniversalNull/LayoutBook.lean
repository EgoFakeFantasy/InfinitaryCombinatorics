import Formalizations.UniversalNull.LayoutNames
import Formalizations.UniversalNull.IndexedSystem
import Formalizations.UniversalNull.DenseProbability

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
set_predicate Printable_d / printable_m (w a k θ E v h) in M using I₀ :=
  ⟪θ ∈ k ∧ E ⊆ a ∧ (∃ x ∈ E, x ∈ a) ∧ (∀ x ∈ E, ∃ j ∈ θ, entry_sat_l(x,j,h)) ∧
    (∀ x ∈ E, ∀ y ∈ E, ∀ j ∈ θ, entry_sat_l(x,j,h) → entry_sat_l(y,j,h) →
      Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
    ∃ A T z f σ, BooleanZF.cba_sat_l(A,T,z) ∧ taggedTop_sat_l(E,v,A,T,z,f) ∧
      probability_sat_l(w,A,T,z,σ)⟫

set_predicate LayoutBook_d / layoutBook_m (a c u Λ I J O H) in M using I₀ :=
  ⟪(∀ i, i ∈ I ↔ layout_sat_l(c,u,Λ,i)) ∧
    (∃ U, Formula.satisfies_isFunctionFromTo_iff(O,I,U)) ∧
    (∃ S, Formula.satisfies_isFunctionFromTo_iff(H,I,S)) ∧
    ∀ i d X θ r E v h W, placed_sat_l(c,u,Λ,i,d,X,θ,r,E,v,h,W) →
      entry_sat_l(i,v,O) ∧ (∀ x, entry_sat_l(i,x,J) ↔ x ∈ a ∧ x ∈ E) ∧
      ∀ g, entry_sat_l(i,g,H) → tagList_sat_l(a,h,r,g)⟫
end

include col oc in
theoremₛ layout_book (a u : M.Domain) :
    ∃ I J O H, LayoutBook_d pairs a c u Λ I J O H := by
  obtain_dep ⟨I,idx⟩ := layouts Z col c u
  obtain_dep ⟨J,O,U,fo,ord⟩ := layout_orders Z oc col idx a
  obtain_dep ⟨H,S,fh,names⟩ := layout_names Z oc col idx a
  refine ⟨I,J,O,H,idx,⟨U,fo⟩,⟨S,fh⟩,?_⟩
  intro i d X θ r E v h W p
  obtain ⟨iv,pt⟩ := ord _ _ _ _ _ _ _ _ _ p
  exact ⟨iv,pt,names _ _ _ _ _ _ _ _ _ p⟩

variable (bk : LayoutBook_d pairs a c u Λ I J O H)
    (atI : Placed_d pairs c u Λ i d X θ r E v h W)
include bk atI in
theoremₛ placed_top (sub : M.MemberSubset E a) (alg : BooleanZF.Cba_d pairs A T z)
    (num : TaggedTop_d pairs E v A T z f) :
    ∃ g, StageAlgebra_d pairs a J O H i A T z f g ∧ TagList_d pairs a h r g := by
  have hi := (bk.1 _).mpr ⟨d,X,θ,r,E,v,h,W,atI⟩
  obtain_dep ⟨_,fh⟩ := bk.2.2.1
  obtain_dep ⟨g,_,ig⟩ := fh.2.2 _ hi
  obtain ⟨iv,pt,names⟩ := bk.2.2.2 _ _ _ _ _ _ _ _ _ atI
  refine ⟨g,⟨alg,ig,E,v,iv,?_,num⟩,names _ ig⟩
  intro x
  exact ⟨fun hx => ⟨sub _ hx,(pt x).mpr ⟨sub _ hx,hx⟩⟩,fun hx => ((pt x).mp hx.2).2⟩

include hw bk atI in
theoremₛ placed_price (ok : Printable_d pairs w a k θ E v h) : StagePrice_d pairs w a J O H i := by
  obtain_dep ⟨_,sub,_,_,_,A,T,z,f,σ,alg,num,pf⟩ := ok
  obtain_dep ⟨g,stage,_⟩ := placed_top Z bk atI sub alg num
  obtain_dep ⟨B,Q,L,F,_,pan,tr,_,pos,_⟩ := representation_in_model Z _ _ _ _ _ hw
    ((boolean_iff Z).mpr alg.toBoolean_d) pf
  exact ⟨A,T,z,f,g,B,Q,L,F,stage,tr,pan,pos⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
