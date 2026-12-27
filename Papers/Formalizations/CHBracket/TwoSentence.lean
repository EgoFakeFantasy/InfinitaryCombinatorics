import Formalizations.CHBracket.ObjectNegative
import InfinitaryCombinatorics.Forcing.Boolean.FiniteReading

/-!
# One internal sentence for all positive finite palettes

The bound is at most two, allowing the two colours to coincide.
Both the size of the palette and the colouring itself are quantified
inside the model. The two selected vertices must be distinct.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Object
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open InfinitaryCombinatorics.Forcing InfinitaryCombinatorics.Forcing.Boolean
open Cardinal

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate Covered_d / covered_m (R A a b) in M using I :=
  ⟪∀ x ∈ A, ∀ y ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(x,y) →
    edge_sat_l(R,x,y,a) ∨ edge_sat_l(R,x,y,b)⟫

set_predicate Thin_d / thin_m (d k c R) in M using I :=
  ⟪∃ A, A ⊆ c ∧ Formula.satisfies_equinumerous_iff(k,A) ∧
    ∃ a ∈ d, ∃ b ∈ d, covered_sat_l(R,A,a,b)⟫

set_predicate Bound_d / bound_m (d k c) in M using I :=
  ⟪(∃ e, e ∈ d) → ∀ R, paint_sat_l(d,c,R) → thin_sat_l(d,k,c,R)⟫

set_predicate AllFinite_d / allFinite_m (w k c) in M using I :=
  ⟪∀ d ∈ w, bound_sat_l(d,k,c)⟫

set_predicate FiniteTheorem_d / finiteTheorem_m () bound in M using I :=
  ⟪∃ w k c, Formula.satisfies_isOmega_iff(w) ∧ firstUncountable_sat_l(w,k) ∧
    nextCard_sat_l(k,c) ∧ allFinite_sat_l(w,k,c)⟫

set_predicate FullCountermodel_d / fullCountermodel_m () bound in M using I :=
  ⟪∃ w k c P, background_sat_l(w,k,c,P) ∧ allFinite_sat_l(w,k,c) ∧ ¬ rainbow_sat_l(w,k,c)⟫

end

def twoColors : Sentence := ⟨finiteTheorem_m,finiteTheorem_m_freeClosed⟩
def fullCountermodel : Sentence := ⟨fullCountermodel_m,fullCountermodel_m_freeClosed⟩

variable {B : Type} [CompleteBooleanAlgebra B]

def paintValue (d c R : Name B) : B :=
  value ⟨![d,c,R],fun _ => d⟩ (paint_m (.bound 0) (.bound 1) (.bound 2))

theorem readPaint (d c R : Name B) : Boolean.Reads (paintValue d c R)
    (fun U => Paint_d U.pairs (U.proj d) (U.proj c) (U.proj R)) := by
  intro U
  rw [paintValue,← U.truth,paint_sat_l U.pairs U.extensional]
  rfl

def thinValue (d k c R : Name B) : B :=
  value ⟨![d,k,c,R],fun _ => d⟩ (thin_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))

theorem readThin (d k c R : Name B) : Boolean.Reads (thinValue d k c R)
    (fun U => Thin_d U.pairs (U.proj d) (U.proj k) (U.proj c) (U.proj R)) := by
  intro U
  rw [thinValue,← U.truth,thin_sat_l U.pairs U.extensional]
  rfl

def boundValue (d k c : Name B) : B :=
  value ⟨![d,k,c],fun _ => d⟩ (bound_m (.bound 0) (.bound 1) (.bound 2))

theorem readBound (d k c : Name B) : Boolean.Reads (boundValue d k c)
    (fun U => Bound_d U.pairs (U.proj d) (U.proj k) (U.proj c)) := by
  intro U
  rw [boundValue,← U.truth,bound_sat_l U.pairs U.extensional]
  rfl

theorem readAllFinite (k c : Name B) : Boolean.Reads (⨅ n, boundValue (num n) k c)
    (fun U => AllFinite_d U.pairs (U.proj naturals) (U.proj k) (U.proj c)) :=
  Reads.allOf num (p := fun d => boundValue d k c)
    (R := fun U d => Bound_d U.pairs d (U.proj k) (U.proj c)) (fun _ => readBound _ k c)

end InfinitaryCombinatorics.Formalizations.CHBracket.Object
