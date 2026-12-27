import Formalizations.CHBracket.MeasuredSource

/-!
# Bounded intersections of a single internal table

Weak amenability marks the positive rows. Below one ordinal bound we
intersect these rows, replacing the other rows by the whole space.
The external list of requested rows need not be an element of the model.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}

namespace Measured
variable (C : Measured κ) {n : ℕ}

theorem table (p : Test (n+2)) (ρ : Fin n → Z) (h : ∀ k, ρ k ∈ C.W.U)
    (P : Stage κ → Stage κ → Prop)
    (e : ∀ i j, p.eval C.W (Fin.cons (idx j) (Fin.cons (idx i) ρ)) ↔ P i j) :
    ∃ R ∈ C.W.U, ∀ i j, rowOf R i j ↔ P i j := by
  let F := fun x y => p.eval C.W (Fin.cons y (Fin.cons x ρ))
  let R := ZFSet.pairSep F (K κ) (K κ)
  refine ⟨R,World.relation C.base C.base p ρ h (fun _ => ZFSet.mem_pairSep),fun i j => ?_⟩
  rw [rowOf,ZFSet.mem_pairSep]
  constructor
  · rintro ⟨x,_,y,_,eq,r⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    exact (e i j).mp r
  exact fun m => ⟨_,entry i,_,entry j,rfl,(e i j).mpr m⟩

theorem before {P : Stage κ → Stage κ → Prop} {R} (m : R ∈ C.W.U)
    (e : ∀ i j, rowOf R i j ↔ P i j) (a : Stage κ) (h : ∀ i < a, ∀ᶠ j in C.U, P i j) :
    ∀ᶠ j in C.U, ∀ i < a, P i j :=
  (C.complete R m a fun i l => (h i l).mono fun j => (e i j).mpr).mono
    fun j v i l => (e i j).mp (v i l)

theorem high (a : Stage κ) : ∀ᶠ j in C.U, a < j := by
  obtain ⟨_,m,e⟩ := C.table (.neg (.eq 0 1)) ![] (fun k => Fin.elim0 k)
    (fun i j => j ≠ i) (fun _ _ => not_congr idx_inj.eq_iff)
  have b := C.before m e a (fun i _ => C.free i)
  exact (b.and (C.free a)).mono fun j h => lt_of_le_of_ne
    (le_of_not_gt (fun l => h.1 j l rfl)) h.2.symm

theorem manyRows (reg : κ.IsRegular) {R} (m : R ∈ C.W.U) {Y : Type}
    (sz : #Y < κ) (f : Y → Stage κ) (pos : ∀ y, ∀ᶠ j in C.U, rowOf R (f y) j) :
    ∀ᶠ j in C.U, ∀ y, rowOf R (f y) j := by
  obtain ⟨a,h⟩ := boundStage reg sz f
  let T := subsetCode {i | ∀ᶠ j in C.U, rowOf R i j}
  have t : T ∈ C.W.U := C.amenable R m
  let p := Test.thenP (.mem 1 2) (.edge 3 1 0) (n := 4)
  obtain ⟨_,u,e⟩ := C.table p ![T,R] (by intro k; fin_cases k <;> [exact t; exact m])
    (fun i j => idx i ∈ T → rowOf R i j) (fun _ _ => Iff.rfl)
  have all (i : Stage κ) (_ : i < a) : ∀ᶠ j in C.U, idx i ∈ T → rowOf R i j := by
    by_cases k : idx i ∈ T
    · have l : ∀ᶠ j in C.U, rowOf R i j := mem_code.mp k
      exact l.mono fun _ v _ => v
    exact Eventually.of_forall fun _ z => (k z).elim
  exact (C.before u e a all).mono fun _ r y => r _ (h y) (mem_code.mpr (pos y))

end Measured

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
