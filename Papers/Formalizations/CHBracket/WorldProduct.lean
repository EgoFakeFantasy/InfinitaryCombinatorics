import Formalizations.CHBracket.WorldCut
import YesMetaZFC.SetTheory.Collection

/-!
# Products without a power set

Two uses of collection give a set containing the pairs. Separation
then forms the actual product, including in models lacking power sets.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {n : ℕ} {W : World} {A B : Z}

namespace Test

def binary (p : Test (n+2)) : BinarySchema n :=
  ⟨.of_open p.form p.closed⟩

theorem binary_iff (p : Test (n+2)) (ρ : Env W.M n) (x y : W.M.Domain) :
    p.binary.denote ρ x y ↔ p.eval W (Fin.cons y.val (Fin.cons x.val (World.vals ρ))) := by
  rw [BinarySchema.denote_iff,binary,Definitional.ClosedFormula.erase_of_open,p.truth,
    World.vals_push,World.vals_push]

end Test

theorem World.collect (a : A ∈ W.U) (p : Test (n+2)) (ρ : Fin n → Z)
    (h : ∀ i, ρ i ∈ W.U) (e : ∀ x ∈ A, ∃ y ∈ W.U, p.eval W (Fin.cons y (Fin.cons x ρ))) :
    ∃ B ∈ W.U, ∀ x ∈ A, ∃ y ∈ B, p.eval W (Fin.cons y (Fin.cons x ρ)) := by
  let η := env ρ h
  have t := W.theory.2 _ (.collection p.binary) η.free
  have co := (Axioms.Schema.collection_sat_iff_d η p.binary).mp
    ((Formula.satisfies_forallClosure_iff η.free (Axioms.Schema.collectionCore p.binary)).mp
      t η.bound) ⟨A,a⟩
  have total : ∀ x : W.M.Domain, x.val ∈ A → ∃ y, p.binary.denote η x y := by
    intro x m
    obtain ⟨y,hy,z⟩ := e _ m
    exact ⟨⟨y,hy⟩,(p.binary_iff η x _).mpr z⟩
  obtain ⟨B,b⟩ := co total
  refine ⟨_,B.property,fun x m => ?_⟩
  obtain ⟨y,hy,q⟩ := b ⟨x,down a m⟩ m
  exact ⟨_,hy,(p.binary_iff η _ _).mp q⟩

theorem World.union (a : A ∈ W.U) : A.sUnion ∈ W.U := by
  obtain ⟨B,hB⟩ := (Axioms.satisfies_union_iff (ℳ := W.M) (fun _ => W.inhabited.some)).mp
    (W.theory.2 _ .union _) ⟨A,a⟩
  suffices A.sUnion = B.val from this ▸ B.property
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨x,m,t⟩
    exact (hB ⟨z,down (down a m) t⟩).mpr ⟨⟨x,down a m⟩,m,t⟩
  · intro t
    obtain ⟨x,hx,hz⟩ := (hB ⟨z,down B.property t⟩).mp t
    exact ⟨_,hx,hz⟩

theorem World.cover (a : A ∈ W.U) (b : B ∈ W.U) :
    ∃ C ∈ W.U, ∀ x ∈ A, ∀ y ∈ B, ZFSet.pair x y ∈ C := by
  have row (x : Z) (hx : x ∈ A) : ∃ u ∈ W.U, ∀ y ∈ B, ZFSet.pair x y ∈ u := by
    let q : Test 3 := .pair 0 2 1
    obtain ⟨u,m,t⟩ := World.collect b q ![x] (by
      intro i
      fin_cases i
      exact down a hx) (fun y hy => ⟨_,W.pair (down a hx) (down b hy),rfl⟩)
    refine ⟨u,m,fun y hy => ?_⟩
    obtain ⟨z,hz,r⟩ := t y hy
    change z = x.pair y at r
    exact r ▸ hz
  let p : Test 3 := .allIn 2 (.edge 1 2 0)
  obtain ⟨C,c,r⟩ := World.collect a p ![B] (by intro i; fin_cases i; exact b) row
  refine ⟨_,World.union c,fun x m y t => ?_⟩
  obtain ⟨u,hu,g⟩ := r x m
  exact ZFSet.mem_sUnion.mpr ⟨u,hu,g y t⟩

theorem World.relation (a : A ∈ W.U) (b : B ∈ W.U) (p : Test (n+2)) (ρ : Fin n → Z)
    (h : ∀ i, ρ i ∈ W.U) {R : Z}
    (e : ∀ z, z ∈ R ↔ ∃ x ∈ A, ∃ y ∈ B, z = ZFSet.pair x y ∧
        p.eval W (Fin.cons y (Fin.cons x ρ))) : R ∈ W.U := by
  obtain ⟨C,c,r⟩ := cover a b
  let σ : Fin (n+2) → Fin (n+5) :=
    Fin.cons 0 (Fin.cons 1 fun i => i.succ.succ.succ.succ.succ)
  let q : Test (n+3) := .exIn 1 (.exIn 3 (.both (.pair 2 1 0) (p.sub σ)))
  let η : Fin (n+2) → Z := Fin.cons A (Fin.cons B ρ)
  have hη : ∀ i, η i ∈ W.U := by
    intro i
    cases i using Fin.cases with
    | zero => exact a
    | succ i =>
      cases i using Fin.cases with
      | zero => exact b
      | succ i => exact h i
  refine World.cut c q η hη ?_
  intro z
  have shift (x y : Z) :
      (Fin.cons y (Fin.cons x (Fin.cons z η))) ∘ σ = Fin.cons y (Fin.cons x ρ) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  rw [e]
  change _ ↔ z ∈ C ∧ ∃ x ∈ A, ∃ y ∈ B, z = ZFSet.pair x y ∧
    p.eval W ((Fin.cons y (Fin.cons x (Fin.cons z η))) ∘ σ)
  simp only [shift]
  refine ⟨fun t => ⟨?_,t⟩,And.right⟩
  obtain ⟨x,hx,y,hy,rfl,_⟩ := t
  exact r x hx y hy

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
