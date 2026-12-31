import Formalizations.CHBracket.SelectionExclusions

/-!
# Records for pruning a countable cover

The key of a record consists of the cover class and the specification.
At a fixed earlier prefix a record is eligible only if the specification
is still realized, and the common value at the chosen coordinate is
unique among all its remaining realizations.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

namespace Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}

set_predicate Remaining_d / selectionRemaining_m (G K D z y) in S :=
  ⟪rd_entry0_sat_l(z,y,G) ∧ ∀ v s i x, kpair0_sat_l(v,z,s) →
    selectionForbid_sat_l(D,v,i,x) → ¬ selectionThrough_sat_l(K,i,x,y)⟫

set_predicate Realized_d / selectionRealized_m (G K P z s D i x) in S :=
  ⟪∃ L, rd_entry0_sat_l(s,L,P) ∧ (∃ u, u ∈ L) ∧
    ∀ y ∈ L, Remaining_d(G,K,D,z,y) ∧ selectionThrough_sat_l(K,i,x,y)⟫

set_predicate Isolated_d / selectionIsolated_m (G K P z s D i x) in S :=
  ⟪Realized_d(G,K,P,z,s,D,i,x) ∧ ∀ y, arrayAgree_sat_l(K,i,x,y) →
    Realized_d(G,K,P,z,s,D,i,y) → selectionEqualAt_sat_l(K,i,x,y)⟫

set_predicate Eligible_d / selectionEligible_m (G K P D r) in S :=
  ⟪∃ v z s i x, selectionRecord_sat_l(r,v,i,x) ∧ kpair0_sat_l(v,z,s) ∧
    Isolated_d(G,K,P,z,s,D,i,x)⟫

set_predicate Candidate_d / selectionCandidate_m (V B K α r) in S :=
  ⟪∃ v ∈ V, ∃ i y, selectionRecord_sat_l(r,v,i,y) ∧ y ⊆ B ∧ α ∈ i ∧
    ∃ t, rd_entry0_sat_l(t,i,K)⟫

theorem remains (sub : S.MemberSubset A D) (r : Remaining_d (S := S) G K D z y) :
    Remaining_d (S := S) G K A z y :=
  ⟨r.1,fun _ _ _ _ p ⟨u,m,e⟩ => r.2 _ _ _ _ p ⟨u,sub _ m,e⟩⟩

theorem earlier_realization (sub : S.MemberSubset A D)
    (r : Realized_d (S := S) G K P₀ z s D i x) : Realized_d (S := S) G K P₀ z s A i x := by
  obtain ⟨L,u,e,t⟩ := r
  exact ⟨L,u,e,fun _ m => ⟨remains sub (t _ m).1,(t _ m).2⟩⟩

theorem comp_isolated (a : Isolated_d (S := S) G K P₀ z s A i x)
    (b : Isolated_d (S := S) G K P₀ z s D i y) (t : Compare_d (S := S) A D)
    (g : Agree_d (S := S) K i x y) : EqualAt_d (S := S) K i x y := by
  rcases t with u|u
  · exact a.2 _ g (earlier_realization u b.1)
  exact fun _ e => (b.2 _ (symmetric g) (earlier_realization u a.1) _ e).symm

theorem record (Z : S.Models ZFC) (v i y : S.Domain) : ∃ r, Record_d (S := S) r v i y := by
  obtain ⟨t,a⟩ := (pairing Z).total v i
  obtain ⟨r,b⟩ := (pairing Z).total t y
  exact ⟨r,t,a,b⟩

theorem eligible (p : Eligible_d (S := S) G K P₀ D r) (d : Record_d (S := S) r v i x) :
    ∃ z s, KPair_d S v z s ∧ Isolated_d (S := S) G K P₀ z s D i x := by
  obtain ⟨_,z,s,_,_,m,n,h⟩ := p
  obtain ⟨rfl,rfl,rfl⟩ := record_unique d m
  exact ⟨z,s,n,h⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
