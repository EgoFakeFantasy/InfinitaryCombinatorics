import Formalizations.CHBracket.FilterReflection

/-!
# Well-foundedness of the internal ultrapower

Use all functions on κ whose graphs are in the possibly nontransitive
source. The relation on representatives is well-founded by simultaneous
realization of countably many internal membership tests.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace Part.Indexed
variable {V : World} {M : Part V} (s : M.Indexed κ)
include s

theorem colGraph {f : Stage κ → Z} (h : graphOn f ∈ M.X) :
    graphOn (M.col ∘ f) ∈ M.W.U := by
  have e (i) := Part.pair (s.elements i) (s.values h i)
  let a := fun i => ZFSet.pair (idx i) (f i)
  have eq : M.col ∘ a = fun i => ZFSet.pair (idx i) (M.col (f i)) := by
    funext i
    exact (e i).2.trans (congrArg (fun z => ZFSet.pair z (M.col (f i))) (s.index i))
  have u := M.hit h
  rw [show graphOn f = ZFSet.range a from rfl,Part.col_range (fun i => (e i).1),eq] at u
  exact u

theorem testGraph {f g : Stage κ → Z} (p : graphOn f ∈ M.X) (q : graphOn g ∈ M.X) :
    subsetCode {i | f i ∈ g i} ∈ M.W.U := by
  have a := s.colGraph p
  have b := s.colGraph q
  let t : Test 3 := .ex (.ex (.both (.edge 3 2 1) (.both (.edge 4 2 0) (.mem 1 0))))
  refine World.section_of s.contains t ![graphOn (M.col ∘ f),graphOn (M.col ∘ g)]
    (by intro k;fin_cases k <;> [exact a;exact b]) _ ?_
  intro i
  change (∃ x ∈ M.W.U, ∃ y ∈ M.W.U,
    (idx i).pair x ∈ graphOn (M.col ∘ f) ∧ (idx i).pair y ∈ graphOn (M.col ∘ g) ∧ x ∈ y) ↔ _
  rw [mem_ofPred_eq]
  constructor
  · rintro ⟨x,_,y,_,h,k,z⟩
    rw [← graphOn_iff.mp h,← graphOn_iff.mp k] at z
    exact (M.member_iff (s.values p i)).mp z
  exact fun h => ⟨_,M.hit (s.values p i),_,M.hit (s.values q i),graphOn_iff.mpr rfl,
    graphOn_iff.mpr rfl,M.member (s.values p i) h⟩

end Part.Indexed

namespace NormalFamily
variable {X : Z}

/-- Representatives, before quotienting by almost-everywhere equality. -/
abbrev Functions (X : Z) (κ : Cardinal.{0}) := {f : Stage κ → Z // graphOn f ∈ X}

def below (d : NormalFamily X κ) (f g : Functions X κ) := {i | f.val i ∈ g.val i} ∈ d.F

def Good (d : NormalFamily X κ) := WellFounded d.below

theorem good {V : World} {M : Part V} (d : NormalFamily M.X κ)
    (s : M.Indexed κ) (u : ℵ₀ < κ) (c : M.closed) : d.Good := by
  let m := d.measure s u
  let C := m.source s.contains (s.omegaClosed u c)
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,h⟩
  have step (n : ℕ) : ∀ᶠ i in C.U, (f (n + 1)).val i ∈ (f n).val i := by
    have b := s.testGraph (f (n+1)).property (f n).property
    exact (m.measure_iff _ b).mpr ⟨b,h n⟩
  obtain ⟨i,hi⟩ := (C.countMeet u (P := fun n i => (f (n+1)).val i ∈ (f n).val i) step).exists
  exact (wellFounded_iff_isEmpty_descending_chain.mp ZFSet.mem_wf).elim
    ⟨fun n => (f n).val i,hi⟩

end NormalFamily

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
