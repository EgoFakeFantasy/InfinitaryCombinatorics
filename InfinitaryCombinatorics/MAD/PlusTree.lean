import InfinitaryCombinatorics.Forcing.MadMillerUnbounded
import InfinitaryCombinatorics.Forcing.MadMillerCohen
import InfinitaryCombinatorics.MAD.Simon

/-!
# Positive-branching trees

O. Guzmán, *There is a ⁺-Ramsey MAD family*, Definition 1(4) and
Lemma 11. As in the Miller trace API, lists record the newest entry
first. A family is tested on trees of arbitrary natural numbers,
not only trees of strictly increasing enumerations.
-/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Forcing.MadMiller
open scoped Function

def PositiveBranching (A : Set (Set ℕ)) (T : Set (List ℕ)) : Prop :=
  [] ∈ T ∧ (∀ ⦃s t⦄, t ∈ T → s <:+ t → s ∈ T) ∧
    ∀ s ∈ T, ¬ InIdeal A {n | n :: s ∈ T}

/-- The tree property for AD families; maximality is a separate assertion. -/
def PlusRamsey (A : Set (Set ℕ)) : Prop :=
  ADFamily A ∧ ∀ T, PositiveBranching A T →
    ∃ x : ℕ → ℕ, (∀ n, path x n ∈ T) ∧ ¬ InIdeal A (range x)

namespace PlusRamsey

variable {A : Set (Set ℕ)} {T : Set (List ℕ)}

private theorem distinct {ι X : Type} [Countable ι]
    (D : ι → Set X) (h : ∀ i, (D i).Infinite) :
    ∃ f : ι → X, Function.Injective f ∧ ∀ i, f i ∈ D i := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat ι
  let I (i : ι) := {j | e j < e i}
  have pick (i) (v : I i → X) : ∃ a ∈ D i, a ∉ range v := by
    have fin : (I i).Finite := (finite_lt_nat (e i)).preimage he.injOn
    haveI := fin.to_subtype
    exact (h i).exists_notMem_finite (finite_range v)
  let f : ι → X := (measure e).wf.fix fun i old =>
    (pick i (fun j => old j.val j.property)).choose
  have good (i) : f i ∈ D i ∧ f i ∉ range (fun j : I i => f j.val) := by
    have eq : f i = (pick i (fun j => f j.val)).choose := WellFounded.fix_eq _ _ _
    exact eq.symm ▸ (pick i (fun j => f j.val)).choose_spec
  have ne (i j) (l : e i < e j) : f i ≠ f j :=
    fun eq => (good j).2 ⟨⟨i,l⟩,eq⟩
  refine ⟨f,fun i j eq => he ?_,fun i => (good i).1⟩
  exact le_antisymm (le_of_not_gt fun l => ne j i l eq.symm)
    (le_of_not_gt fun l => ne i j l eq)

theorem distinct_rows (hA : MAD A) (hT : PositiveBranching A T) :
    ∃ a : T → Set ℕ, Function.Injective a ∧ (∀ s, a s ∈ A) ∧
    ∃ Y : T → Set ℕ, (∀ s, (Y s).Infinite) ∧
      (∀ s, Y s ⊆ {n | n :: s.val ∈ T} ∩ a s) ∧ Pairwise (Disjoint on Y) := by
  let D (s : T) := {n | n :: s.val ∈ T}
  obtain ⟨a,ha,mem⟩ := distinct (fun s : T => traces A (D s))
    (fun s => Simon.infinite_traces hA (hT.2.2 _ s.property))
  obtain ⟨f,hf,h⟩ := distinct (fun p : T × ℕ => D p.1 ∩ a p.1) (fun p => (mem p.1).2)
  refine ⟨a,ha,fun s => (mem s).1,fun s => range (fun i => f (s,i)),fun s =>
    infinite_range_of_injective (fun _ _ e => (Prod.mk.inj (hf e)).2),?_,?_⟩
  · rintro s _ ⟨i,rfl⟩
    exact h (s,i)
  intro s t ne
  apply disjoint_left.mpr
  rintro _ ⟨i,rfl⟩ ⟨j,e⟩
  exact ne (Prod.mk.inj (hf e.symm)).1

private def grow (Y : T → Set ℕ) : List ℕ → Prop
  | [] => True
  | n :: s => grow Y s ∧ ∃ h : s ∈ T, n ∈ Y ⟨s,h⟩

/-- A regular subtree: infinitely branching at every node, with an
eventual escape condition for each individual ideal-small set. -/
structure Regular (A : Set (Set ℕ)) (S : Set (List ℕ)) : Prop where
  root : [] ∈ S
  down : ∀ ⦃s t⦄, t ∈ S → s <:+ t → s ∈ S
  infinite : ∀ s ∈ S, {n | n :: s ∈ S}.Infinite
  escape : ∀ B, InIdeal A B → ∃ N, ∀ s ∈ S, N ≤ s.length →
    ({n | n :: s ∈ S} ∩ B).Finite

/-- Guzmán's Lemma 11, including disjoint immediate successor sets.
The regularity conclusion records exactly where MAD rather than AD is
needed below. -/
theorem regular_subtree (hA : MAD A) (hT : PositiveBranching A T) :
    ∃ S ⊆ T, Regular A S ∧
      (∃ a : S → Set ℕ, Function.Injective a ∧ ∀ s, a s ∈ A ∧
        {n | n :: s.val ∈ S} ⊆ a s) ∧
      Pairwise (fun s t : S => Disjoint {n | n :: s.val ∈ S} {n | n :: t.val ∈ S}) := by
  obtain ⟨a,ha,mem,Y,inf,sub,dis⟩ := distinct_rows hA hT
  let S := {s | grow Y s}
  have st : S ⊆ T := by
    intro u h
    cases u with
    | nil => exact hT.1
    | cons i s =>
      obtain ⟨hs,h⟩ := (show grow Y (i :: s) from h).2
      exact (sub ⟨s,hs⟩ h).1
  have rows (s) (hs : s ∈ S) : {n | n :: s ∈ S} = Y ⟨s,st hs⟩ := by
    ext n
    change grow Y (n :: s) ↔ _
    exact ⟨fun h => h.2.choose_spec,fun h => ⟨hs,st hs,h⟩⟩
  let incl : S → T := Set.inclusion st
  have inj : Function.Injective incl := Set.inclusion_injective st
  refine ⟨S,st,⟨trivial,?_,?_,?_⟩,⟨a ∘ incl,ha.comp inj,?_⟩,?_⟩
  · rintro s _ h ⟨t,rfl⟩
    induction t with
    | nil => exact h
    | cons n t ih => exact ih (show grow Y (n :: (t ++ s)) from h).1
  · intro s hs
    rw [rows s hs]
    exact inf _
  · intro B hb
    have fin := (ideal_traces_finite hA.1.2 hb).preimage ha.injOn
    obtain ⟨m,hm⟩ := (fin.image fun x => x.val.length).bddAbove
    refine ⟨m+1,fun s hs l => ?_⟩
    rw [rows s hs]
    let u : T := ⟨s,st hs⟩
    have f : (B ∩ a u).Finite := by
      by_contra bad
      exact l.not_gt (Nat.lt_succ_of_le (hm (mem_image_of_mem _
        (show u ∈ a ⁻¹' traces A B from ⟨mem u,bad⟩))))
    exact f.subset fun n hn => ⟨hn.2,(sub u hn.1).2⟩
  · intro s
    rw [rows s.val s.property]
    exact ⟨mem _,(sub _).trans inter_subset_right⟩
  · intro s t ne
    rw [rows s.val s.property,rows t.val t.property]
    exact dis (inj.ne ne)

end PlusRamsey
end InfinitaryCombinatorics.MADTheory
