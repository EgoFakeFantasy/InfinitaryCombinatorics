import Formalizations.CHBracket.MeasuredTables

/-!
# External countable intersections

For a countable family we can use the sequence of internal witnesses
directly. This proves external countable completeness of the generated
filter and closure of the source under countable intersections.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}

namespace Measured
variable (C : Measured κ) {A : Z}

theorem countMeet (u : ℵ₀ < κ) {Y : Type} [Countable Y] {P : Y → Stage κ → Prop}
    (h : ∀ y, ∀ᶠ i in C.U, P y i) : ∀ᶠ i in C.U, ∀ y, P y i := by
  choose A a e b using fun y => C.inside _ (h y)
  obtain ⟨k,⟨f⟩⟩ := Hull.enumeration (κ := κ) (mk_le_aleph0 (α := Y) |>.trans_lt u)
  have : Countable (Iio k) := f.injective.countable
  let L := seq k (A ∘ f)
  have r : L ∈ C.W.U := C.closed _ _ fun i => a (f i)
  let q : Test 3 := .ex (.both (.edge 3 2 0) (.mem 1 0))
  let D (i j : Stage κ) := ∃ z ∈ C.W.U, (idx i).pair z ∈ L ∧ idx j ∈ z
  obtain ⟨_,m,v⟩ := C.table q ![L] (by intro i;fin_cases i;exact r) D (fun _ _ => Iff.rfl)
  have pos (i) (hi : i < k) : ∀ᶠ j in C.U, D i j := by
    let t : Iio k := ⟨i,hi⟩
    exact (e (f t)).mono fun _ w => ⟨_,a (f t),(seq_iff (a := t)).mpr rfl,w⟩
  refine (C.before m v k pos).mono fun j w y => ?_
  obtain ⟨i,rfl⟩ := f.surjective y
  obtain ⟨z,_,mem,yes⟩ := w i.val i.property
  have eq : A (f i) = z := (seq_iff (a := i)).mp mem
  exact b _ _ (eq.symm ▸ yes)

theorem intersection (a : A ∈ C.W.U) {Y : Type} [Countable Y] (s : #Y < κ) (f : Y → Z)
    (h : ∀ y, f y ∈ C.W.U) :
    ∃ R ∈ C.W.U, (∀ x, x ∈ R ↔ x ∈ A ∧ ∀ y, x ∈ f y) := by
  obtain ⟨i,⟨b⟩⟩ := Hull.enumeration s
  have : Countable (Iio i) := b.injective.countable
  let v := f ∘ b
  let R := seq i v
  have r : R ∈ C.W.U := C.closed _ v fun k => h (b k)
  let ρ := ![idx i,R]
  have m : ∀ k, ρ k ∈ C.W.U := by
    intro k
    fin_cases k <;> [exact C.src i; exact r]
  let S := ZFSet.sep (fun x => Witness.meetTest.eval C.W (Fin.cons x ρ)) A
  have t : S ∈ C.W.U := World.separate a Witness.meetTest ρ m
  have sep (x) : x ∈ S ↔ x ∈ A ∧ Witness.meetTest.eval C.W (Fin.cons x ρ) := ZFSet.mem_sep
  refine ⟨S,t,?_⟩
  intro x
  rw [sep]
  apply and_congr_right'
  change (∀ z ∈ idx i, ∃ u ∈ C.W.U, ZFSet.pair z u ∈ R ∧ x ∈ u) ↔ _
  constructor
  · intro g y
    obtain ⟨k,rfl⟩ := b.surjective y
    obtain ⟨u,_,e,hx⟩ := g (idx k.val) (below.mpr ⟨k,rfl⟩)
    have he : f (b k) = u := (seq_iff (a := k) (f := v)).mp e
    exact he.symm ▸ hx
  · intro g z hz
    obtain ⟨k,rfl⟩ := below.mp hz
    exact ⟨_,h (b k),(seq_iff (a := k) (f := v)).mpr rfl,g (b k)⟩

end Measured

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
