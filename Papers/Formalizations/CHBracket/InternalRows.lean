import Formalizations.CHBracket.MeasuredSource

/-!
# Coding the sequence of sections of an internal relation

Collection supplies a common codomain for all the sections. Separation
in the Cartesian product then gives the graph of the sequence. Both
operations are available in the source without a power set axiom.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}

namespace World
variable {W : World} {A R : Z} {n : ℕ}

theorem relationOfFunction (a : A ∈ W.U) (p : Test (n+2)) (ρ : Fin n → Z)
    (h : ∀ i, ρ i ∈ W.U) (g : Z → Z) (inside : ∀ x ∈ A, g x ∈ W.U)
    (spec : ∀ x ∈ A, ∀ y ∈ W.U, p.eval W (Fin.cons y (Fin.cons x ρ)) ↔ g x = y)
    {F : Z} (eq : ∀ z, z ∈ F ↔ ∃ x ∈ A, z = ZFSet.pair x (g x)) :
    F ∈ W.U := by
  obtain ⟨B,b,t⟩ := collect a p ρ h fun x m =>
    ⟨g x,inside x m,(spec x m _ (inside x m)).mpr rfl⟩
  refine relation a b p ρ h ?_
  intro z
  rw [eq]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,m,c⟩ := t x hx
    exact ⟨x,hx,y,m,congrArg _ ((spec x hx y (down b m)).mp c),c⟩
  rintro ⟨x,hx,y,m,rfl,c⟩
  exact ⟨x,hx,congrArg _ ((spec x hx y (down b m)).mp c).symm⟩

def cutRow (κ : Cardinal.{0}) (R x : Z) :=
  ZFSet.sep (fun y => ZFSet.pair x y ∈ R) (K κ)

theorem row_code (R : Z) (i : Stage κ) :
    cutRow κ R (idx i) = subsetCode {j | rowOf R i j} := by
  apply ZFSet.ext
  intro y
  constructor
  · intro m
    obtain ⟨z,t⟩ := ZFSet.mem_sep.mp m
    obtain ⟨j,rfl⟩ := entries.mp z
    exact mem_code.mpr t
  intro m
  obtain ⟨j,rfl⟩ := entries.mp (code_subset _ m)
  exact ZFSet.mem_sep.mpr ⟨entry _,mem_code.mp m⟩

theorem series (a : A ∈ W.U) (base : K κ ∈ W.U) (r : R ∈ W.U)
    {I : Type} (d : I → Stage κ) (span : ∀ x, x ∈ A ↔ ∃ i, idx (d i) = x) :
    ZFSet.range (fun i => ZFSet.pair (idx (d i)) (subsetCode {j | rowOf R (d i) j})) ∈ W.U := by
  let p : Test 3 := .edge 2 1 0
  let t : Test 4 := p.specifies.sub ![0,2,1,3]
  let ρ := ![K κ,R]
  have m : ∀ k, ρ k ∈ W.U := by intro k; fin_cases k <;> [exact base;exact r]
  refine relationOfFunction a t ρ m (cutRow κ R) ?_ ?_ ?_
  · intro x hx
    exact separate base p ![x,R] (by intro k; fin_cases k <;> [exact down a hx;exact r])
  · intro x _ y hy
    change p.specifies.eval W (Fin.cons y (Fin.cons (K κ) ![x,R])) ↔ _
    rw [Test.specifies_iff p ![x,R] hy base]
    exact ⟨fun e => ZFSet.ext fun z => ZFSet.mem_sep.trans (e z).symm,
      fun e z => by rw [← e];exact ZFSet.mem_sep⟩
  intro z
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,(span _).mpr ⟨i,rfl⟩,congrArg _ (row_code _ _).symm⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨i,rfl⟩ := (span x).mp hx
  exact ⟨i,congrArg _ (row_code _ _).symm⟩

end World

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
