import Formalizations.CHBracket.RamseyIntersection

/-!
# The derived filter

We close the sets measured positively by the embedding upwards among
all subsets of the index type. Only predicates represented in the source
are required to be decided by this filter.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

namespace Witness

variable {κ : Cardinal.{0}} (C : Witness κ) {n : ℕ}

def large (P : Stage κ → Prop) :=
  ∃ A ∈ C.W.U, K κ ∈ C.e.j A ∧ ∀ i, idx i ∈ A → P i

theorem at_seed (p : Test (n+1)) (ρ : Fin n → Z) (h : ∀ i, ρ i ∈ C.W.U)
    (t : p.eval C.V (Fin.cons (K κ) (C.e.j ∘ ρ))) :
    C.large (fun i => p.eval C.W (Fin.cons (idx i) ρ)) := by
  let A := ZFSet.sep (fun x => p.eval C.W (Fin.cons x ρ)) (K κ)
  have a : A ∈ C.W.U := World.separate C.base p ρ h
  have eq (x) : x ∈ A ↔ x ∈ K κ ∧ p.eval C.W (Fin.cons x ρ) := ZFSet.mem_sep
  exact ⟨A,a,(C.e.image p ρ h C.base a eq _).mpr ⟨C.moves,t⟩,
    fun i m => ((eq _).mp m).2⟩

def U : Filter (Stage κ) where
  sets := {s | C.large (· ∈ s)}
  univ_sets := ⟨_,C.base,C.moves,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨A,hA,t,e⟩ l
    exact ⟨A,hA,t,fun i h => l (e i h)⟩
  inter_sets := by
    rintro _ _ ⟨A,hA,t,e⟩ ⟨B,hB,u,d⟩
    let p : Test 3 := .both (.mem 0 1) (.mem 0 2)
    obtain ⟨R,r,m,g⟩ := C.at_seed p ![A,B] (by
      intro i
      fin_cases i <;> [exact hA; exact hB]) ⟨t,u⟩
    exact ⟨R,r,m,fun i h => ⟨e i (g i h).1,d i (g i h).2⟩⟩

instance proper : C.U.NeBot := by
  constructor
  intro bad
  have z : ∀ᶠ _ in C.U, False := by rw [bad]; simp
  obtain ⟨A,hA,t,e⟩ := (show C.large (fun _ => False) from z)
  let p : Test 2 := .exIn 0 (.mem 0 2)
  have r := C.e.iff p ![K κ,A] (by
    intro i
    fin_cases i <;> [exact C.base; exact hA])
  obtain ⟨x,m,hx⟩ := r.mpr ⟨_,C.moves,t⟩
  obtain ⟨i,rfl⟩ := entries.mp m
  exact e i hx

theorem value (p : Test (n+1)) (ρ : Fin n → Z) (h : ∀ i, ρ i ∈ C.W.U) :
    (∀ᶠ i in C.U, p.eval C.W (Fin.cons (idx i) ρ)) ↔
      p.eval C.V (Fin.cons (K κ) (C.e.j ∘ ρ)) := by
  refine ⟨fun u => ?_,C.at_seed p ρ h⟩
  by_contra bad
  have v : ∀ᶠ i in C.U, ¬ p.eval C.W (Fin.cons (idx i) ρ) := C.at_seed p.neg ρ h bad
  obtain ⟨_,yes,no⟩ := (u.and v).exists
  exact no yes

theorem decides (p : Test (n+1)) (ρ : Fin n → Z) (h : ∀ i, ρ i ∈ C.W.U)
    (P : Stage κ → Prop) (eq : ∀ i, p.eval C.W (Fin.cons (idx i) ρ) ↔ P i) :
    (∀ᶠ i in C.U, P i) ∨ ∀ᶠ i in C.U, ¬ P i := by
  by_cases b : p.eval C.V (Fin.cons (K κ) (C.e.j ∘ ρ))
  · exact .inl (((C.value p ρ h).mpr b).mono fun i z => (eq i).mp z)
  exact .inr (((C.value p.neg ρ h).mpr b).mono fun i z g => z ((eq i).mpr g))

theorem free (i : Stage κ) : ∀ᶠ j in C.U, j ≠ i := by
  let p : Test 2 := .neg (.eq 0 1)
  apply ((C.value p ![idx i] (by intro k; fin_cases k; exact C.src i)).mpr ?_).mono
  · exact fun j z r => z (congrArg idx r)
  change K κ ≠ C.e.j (idx i)
  rw [C.fixed]
  exact fun r => ZFSet.mem_irrefl (K κ) (r.symm ▸ entry i)

theorem meet {Y : Type} (s : #Y < κ) {P : Y → Stage κ → Prop}
    (h : ∀ y, ∀ᶠ i in C.U, P y i) : ∀ᶠ i in C.U, ∀ y, P y i := by
  have g : ∀ y, C.large (P y) := h
  unfold large at g
  choose A a m b using g
  obtain ⟨R,r,d,l⟩ := C.intersection C.base s A a
  exact (show C.large (fun i => ∀ y, P y i) from
    ⟨R,r,l _ C.moves m,fun i e y => b y i (((d _).mp e).2 y)⟩)

theorem high (i : Stage κ) : ∀ᶠ j in C.U, i < j := by
  let p : Test 2 := .mem 1 0
  apply ((C.value p ![idx i] (by intro k; fin_cases k; exact C.src i)).mpr ?_).mono
  · exact fun j z => (idx_lt _ _).mp z
  change C.e.j (idx i) ∈ K κ
  rw [C.fixed]
  exact entry i

end Witness

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
