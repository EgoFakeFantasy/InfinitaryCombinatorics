import Formalizations.CHBracket.RestrictedLos

/-!
# Simultaneous closure of two families

Each list of fewer than κ arguments in the union is already present
before some step. No monotonicity of the choice operations is needed.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection
variable {κ : Cardinal.{0}}

abbrev Stream (κ : Cardinal.{0}) := Stage κ → Node κ
abbrev Pool (κ : Cardinal.{0}) := Set (Node κ) × Set (Stream κ)
abbrev Bounded (p : Pool κ) := Fits κ p.1 ∧ Fits κ p.2

def batch {I : Type} (f : I → Pool κ) : Pool κ :=
  (⋃ i, (f i).1, ⋃ i, (f i).2)

theorem batch_bounded {I : Type} (l : ℵ₀ ≤ κ) (s : #I ≤ κ) (f : I → Pool κ)
    (b : ∀ i, Bounded (f i)) : Bounded (batch f) :=
  ⟨Fits.lift_bunch l s _ (fun i => (b i).1),Fits.lift_bunch l s _ (fun i => (b i).2)⟩

variable (step : Pool κ → Pool κ)

def roundAt (i : Stage κ) : Pool κ :=
  step (batch (fun j : Iio i => roundAt j.val))
termination_by i
decreasing_by exact j.property

def previous (i : Stage κ) : Pool κ := batch (fun j : Iio i => roundAt step j.val)
def unionAll := batch (roundAt step)

theorem already (i : Stage κ) : step (previous step i) ≤ unionAll step := by
  have e : step (previous step i) = roundAt step i := (roundAt.eq_1 step i).symm
  rw [e]
  exact ⟨subset_iUnion (fun j => (roundAt step j).1) i,subset_iUnion (fun j => (roundAt step j).2) i⟩

variable (m : MeasureAt κ)
include m

theorem bounded (h : ∀ p, Bounded p → Bounded (step p)) : Bounded (unionAll step) := by
  refine batch_bounded m.unc.le (mk_ord_toType κ).le _ ?_
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [roundAt]
    exact h _ (batch_bounded m.unc.le (MeasureAt.initial i).le _ (fun j => ih j.val j.property))

theorem captured {X : Type 1} {Y : Type} (a : Stage κ → Set X) (s : #Y < κ)
    (f : Y → X) (h : ∀ y, f y ∈ ⋃ i, a i) :
    ∃ i : Stage κ, ∀ y, f y ∈ ⋃ j : Iio i, a j.val := by
  choose j hj using fun y => mem_iUnion.mp (h y)
  obtain ⟨i,hi⟩ := (m.meet s (P := fun y i => j y < i) (fun y => m.high (j y))).exists
  exact ⟨i,fun y => mem_iUnion.mpr ⟨⟨_,hi y⟩,hj y⟩⟩

theorem captured_left {Y : Type} (s : #Y < κ) (f : Y → Node κ)
    (h : ∀ y, f y ∈ (unionAll step).1) :
    ∃ p, (∀ y, f y ∈ p.1) ∧ step p ≤ unionAll step := by
  obtain ⟨i,hi⟩ := captured m (fun j => (roundAt step j).1) s f h
  exact ⟨previous step i,hi,already step i⟩

theorem captured_right {Y : Type} (s : #Y < κ) (f : Y → Stream κ)
    (h : ∀ y, f y ∈ (unionAll step).2) :
    ∃ p, (∀ y, f y ∈ p.2) ∧ step p ≤ unionAll step := by
  obtain ⟨i,hi⟩ := captured m (fun j => (roundAt step j).2) s f h
  exact ⟨previous step i,hi,already step i⟩

end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
