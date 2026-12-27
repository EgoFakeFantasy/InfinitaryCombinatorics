import Formalizations.CHBracket.Realization

/-!
# Collapsing representatives without a quotient

Countable completeness rules out descending chains. A representative
is mapped to the set of images of all of its predecessors.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection
variable {κ : Cardinal.{0}} {m : MeasureAt κ} {n : ℕ}
namespace Samples
variable (S : Samples m)

def pred (a b : S.tgt) := ∀ᶠ i in m.U, E (a.val i) (b.val i)

theorem wf : WellFounded S.pred := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,h⟩
  obtain ⟨i,hi⟩ := (m.all_countable
    (P := fun n i => E ((f (n+1)).val i) ((f n).val i)) h).exists
  exact (wellFounded_iff_isEmpty_descending_chain.mp ZFSet.mem_wf).elim
    ⟨fun n => ((f n).val i).val,hi⟩

def contents (a : S.tgt) (f : ∀ b, S.pred b a → Z) : Z := by
  let := S.smallTgt.small
  exact ZFSet.range (fun b : {b : S.tgt // S.pred b a} => f b.val b.property)

def collapse : S.tgt → Z := S.wf.fix (C := fun _ => Z) S.contents

theorem predecessor (a : S.tgt) (x : Z) :
    x ∈ S.collapse a ↔ ∃ b, S.pred b a ∧ S.collapse b = x := by
  have eq : S.collapse a = S.contents a (fun b _ => S.collapse b) :=
    S.wf.fix_eq (C := fun _ => Z) S.contents a
  let := S.smallTgt.small
  rw [eq]
  refine (ZFSet.mem_range (f := fun b : {b : S.tgt // S.pred b a} => S.collapse b.val)
    (x := x)).trans ?_
  exact ⟨fun ⟨b,e⟩ => ⟨b.val,b.property,e⟩,fun ⟨b,h,e⟩ => ⟨⟨b,h⟩,e⟩⟩

theorem below_image {a b : S.tgt} (h : S.pred a b) : S.collapse a ∈ S.collapse b :=
  (S.predecessor _ _).mpr ⟨a,h,rfl⟩

theorem replace {a b c : S.tgt} (h : a.val =ᶠ[m.U] b.val) :
    S.pred c a ↔ S.pred c b :=
  eventually_congr (h.mono fun _ e => by rw [e])

theorem congruent {a b : S.tgt} (h : a.val =ᶠ[m.U] b.val) : S.collapse a = S.collapse b := by
  apply ZFSet.ext
  intro x
  rw [S.predecessor,S.predecessor]
  exact exists_congr fun _ => and_congr_left' (S.replace h)

def separate (a b : S.tgt) : S.tgt :=
  ⟨_,S.tgtClosed.sep _ a.property _ b.property⟩

theorem separates {a b : S.tgt} (e : ∀ᶠ i in m.U, ¬ (a.val i).val ⊆ (b.val i).val) :
    S.pred (S.separate a b) a ∧ ¬ S.pred (S.separate a b) b := by
  have t := e.mono fun _ hi => diff_spec m.unc.le hi
  refine ⟨t.mono (fun _ u => u.1),fun bad => ?_⟩
  obtain ⟨_,⟨_,h⟩,k⟩ := (t.and bad).exists
  exact h k

end Samples
end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
