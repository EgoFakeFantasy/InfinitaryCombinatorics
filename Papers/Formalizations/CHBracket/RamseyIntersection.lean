import Formalizations.CHBracket.RamseyEmbedding

/-!
# Small intersections in the source and at the critical point

Enumerate a short family by an initial segment. Closure puts the
sequence in the source. The indices are fixed, so its elementary
image has the required entries even for sets that move.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

namespace Witness

variable {κ : Cardinal.{0}} (C : Witness κ) {A : Z}

def meetTest : Test 3 :=
  .allIn 1 (.ex (.both (.edge 4 1 0) (.mem 2 0)))

theorem intersection (a : A ∈ C.W.U) {Y : Type} (s : #Y < κ) (f : Y → Z)
    (h : ∀ y, f y ∈ C.W.U) :
    ∃ R ∈ C.W.U, (∀ x, x ∈ R ↔ x ∈ A ∧ ∀ y, x ∈ f y) ∧
      (∀ x ∈ C.e.j A, (∀ y, x ∈ C.e.j (f y)) → x ∈ C.e.j R) := by
  obtain ⟨i,⟨b⟩⟩ := Hull.enumeration s
  let v := f ∘ b
  let R := seq i v
  have r : R ∈ C.W.U := C.closed _ v fun k => h (b k)
  let ρ := ![idx i,R]
  have m : ∀ k, ρ k ∈ C.W.U := by
    intro k
    fin_cases k <;> [exact C.src i; exact r]
  let S := ZFSet.sep (fun x => meetTest.eval C.W (Fin.cons x ρ)) A
  have t : S ∈ C.W.U := World.separate a meetTest ρ m
  have sep (x) : x ∈ S ↔ x ∈ A ∧ meetTest.eval C.W (Fin.cons x ρ) := ZFSet.mem_sep
  refine ⟨S,t,?_,?_⟩
  · intro x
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
  · intro x hx g
    refine (C.e.image meetTest ρ m a t sep x).mpr ⟨hx,?_⟩
    change ∀ z ∈ C.e.j (idx i), ∃ u ∈ C.V.U, ZFSet.pair z u ∈ C.e.j R ∧ x ∈ u
    rw [C.fixed]
    intro z hz
    obtain ⟨k,rfl⟩ := below.mp hz
    exact ⟨_,C.e.maps (h (b k)),(C.fixed_pair r (h (b k)) _).mpr
      ((seq_iff (a := k) (f := v)).mpr rfl),g (b k)⟩

end Witness

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
