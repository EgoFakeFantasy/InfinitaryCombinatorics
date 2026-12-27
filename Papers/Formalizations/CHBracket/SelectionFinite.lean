import Formalizations.CHBracket.SelectionExtension

/-!
# A uniform cell on a subcone for each finite cover

The finite induction is performed in the model. It does not assume
that an internal finite palette has an external enumeration.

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

set_predicate LocalCell_d / selectionCell_m (R F H c a) in S :=
  ⟪∃ A ∈ F, ∀ x ∈ A, rd_entry0_sat_l(c,x,R) → rd_entry0_sat_l(x,a,H)⟫

set_predicate Avoid_d / selectionAvoid_m (X O R F H o d D) in S :=
  ⟪D ⊆ d → ∃ c ∈ O, selectionSubcone_sat_l(X,R,o,c) ∧ ∃ A ∈ F,
    ∀ x ∈ A, rd_entry0_sat_l(c,x,R) → ∀ a ∈ D, ¬ rd_entry0_sat_l(x,a,H)⟫

namespace Maximal
variable (h : Maximal (S := S) X O R F)
include h

theorem finite_cover (Z : S.Models ZFC) (hw : S.IsOmega w) (b : Cones (S := S) X O R)
    (e : S.mem o O) (fin : Finite_d (pairing Z) w d)
    (total : ∀ x, S.mem x X → ∃ a, S.mem a d ∧ Rd_entry_d x a H) :
    ∃ c, S.mem c O ∧ Subcone_d (S := S) X R o c ∧
      ∃ a, S.mem a d ∧ LocalCell_d (S := S) R F H c a := by
  by_contra bad
  let ρ := (((((((Definable.nilEnv X).push X).push O).push R).push F).push H).push o).push d
  let φ : UnarySchema 7 := {
    code := closedₛ selectionAvoid_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read D : φ.denote ρ D ↔ Avoid_d (S := S) X O R F H o d D :=
    readₛ selectionAvoid_sat_l Z.1 (ρ.push D) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  suffices v : φ.denote ρ d by
    obtain ⟨c,l,_,A,m,r⟩ := (read _).mp v (fun _ a => a)
    obtain ⟨x,t,u⟩ := h.hit m l
    obtain ⟨a,g,j⟩ := total x (h.sub m _ t)
    exact r _ t u _ g j
  refine ZF.finite_ind_l (pairing Z) (ZFC.models_zf_l Z) hw φ ρ ?_ ?_ d fin
  · intro E emp
    exact (read _).mpr fun _ =>
      ⟨o,e,fun _ _ v => v,X,h.basis.1,fun _ _ _ _ y => (emp _ y).elim⟩
  intro D a E _ ih ins
  apply (read _).mpr
  intro sub
  obtain ⟨c,mc,r,A,f,g⟩ := (read D).mp ih fun _ z => sub _ ((ins _).mpr (.inl z))
  have ma := sub a ((ins _).mpr (.inr rfl))
  rcases h.decide Z b mc H a with v|⟨o',mo,t,B,l,y⟩
  · exact (bad ⟨c,mc,r,a,ma,v⟩).elim
  obtain ⟨C,m,p,q⟩ := h.both f l
  refine ⟨o',mo,fun _ z u => r _ z (t _ z u),C,m,?_⟩
  intro x j v a' k
  rcases (ins _).mp k with k'|rfl
  · exact g x (p _ j) (t _ (h.sub m _ j) v) _ k'
  exact y _ (q _ j) v

end Maximal
end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
