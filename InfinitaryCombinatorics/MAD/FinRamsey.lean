import InfinitaryCombinatorics.MAD.FinSelective

/-!
# Positive trees for the finite-set lift

Theorem 19(2) ↔ (3) of Chodounský–Guzmán–Hrušák. Distinguish this
property of the finite-set lift from the ⁺-Ramsey property of a MAD
family on the underlying naturals. Both use trees with the newest node
first. At stage n we prepare successors for the first n+1 possible
histories. Sparse selection lets us pay for every actual history.
-/
namespace InfinitaryCombinatorics.SetIdeal

open Set

variable {J : SetIdeal ℕ}

namespace LiftTree

def history (x : ℕ → Finset ℕ) : ℕ → List (Finset ℕ)
  | 0 => []
  | n+1 => x n :: history x n

@[simp] theorem length_history (x : ℕ → Finset ℕ) (n : ℕ) :
    (history x n).length = n := by
  induction n <;> simp_all [history]

/-- A tree of actual nonempty finite blocks, not further restricted by
order, disjointness or increasing minima. -/
def Branching (J : SetIdeal ℕ) (T : Set (List (Finset ℕ))) : Prop :=
  [] ∈ T ∧ (∀ ⦃s t⦄, t ∈ T → s <:+ t → s ∈ T) ∧
    ∀ s ∈ T, J.FinPositive ((fun t : Finset ℕ => (t : Set ℕ)) '' {t | t :: s ∈ T})

def Good (X : ℕ → Set (Set ℕ)) : List (Finset ℕ) → Prop
  | [] => True
  | t :: s => Good X s ∧ (t : Set ℕ) ∈ X s.length

theorem branching_good {X : ℕ → Set (Set ℕ)} (h : ∀ n, J.FinPositive (X n)) :
    Branching J {s | Good X s} := by
  refine ⟨trivial,?_,?_⟩
  · rintro s t ht ⟨u,rfl⟩
    induction u with
    | nil => exact ht
    | cons i u ih => exact ih (show Good X (u ++ s) from ht.1)
  intro s hs
  have eq : (fun t : Finset ℕ => (t : Set ℕ)) '' {t | Good X (t :: s)} = X s.length := by
    ext a
    constructor
    · rintro ⟨t,m,rfl⟩
      exact m.2
    intro ma
    have fin := ((h _).1 _ ma).1
    exact ⟨fin.toFinset,⟨hs,by simpa using ma⟩,fin.coe_toFinset⟩
  exact eq.symm ▸ h s.length

end LiftTree

open LiftTree

/-- The range must itself be a positive family of blocks. Positivity
of the union of those blocks alone would be insufficient. -/
def FinRamsey (J : SetIdeal ℕ) : Prop :=
  ∀ T, Branching J T → ∃ x : ℕ → Finset ℕ, (∀ n, history x n ∈ T) ∧
    J.FinPositive (range fun n => (x n : Set ℕ))

theorem FinRamsey.selective (hr : J.FinRamsey) : J.FinSelective := by
  intro X hX
  obtain ⟨x,hx,hp⟩ := hr _ (branching_good hX)
  refine ⟨fun n => (x n : Set ℕ),fun n => ?_,hp⟩
  have h : Good X (x n :: history x n) := hx (n+1)
  simpa using h.2

private theorem bundles {R : ℕ → Set (Set ℕ)} (hr : ∀ i, J.FinPositive (R i)) (n : ℕ) :
    J.FinPositive {s | s.Finite ∧ s.Nonempty ∧ ∀ i ≤ n, ∃ u ∈ R i, u ⊆ s} := by
  refine ⟨fun _ h => ⟨h.1,h.2.1⟩,?_⟩
  intro b hb
  choose u m d using fun i => (hr i).2 b hb
  let s := ⋃ i ∈ Iic n, u i
  have sub (i) (l : i ≤ n) : u i ⊆ s := fun _ m => mem_iUnion₂.mpr ⟨i,l,m⟩
  have fin : s.Finite := (finite_Iic n).biUnion fun i _ => ((hr i).1 _ (m i)).1
  refine ⟨s,⟨fin,((hr 0).1 _ (m 0)).2.mono (sub _ (Nat.zero_le n)),
    fun i l => ⟨u i,m i,sub i l⟩⟩,disjoint_left.mpr ?_⟩
  intro i hi
  obtain ⟨j,_,t⟩ := mem_iUnion₂.mp hi
  exact disjoint_left.mp (d j) t

theorem FinSelective.ramsey (hs : J.FinSelective) (hj : J.Admissible) : J.FinRamsey := by
  classical
  intro T hT
  haveI : Nonempty T := ⟨⟨[],hT.1⟩⟩
  obtain ⟨e,sur⟩ := exists_surjective_nat T
  obtain ⟨r,er⟩ := sur ⟨[],hT.1⟩
  let R (i : ℕ) := (fun t : Finset ℕ => (t : Set ℕ)) '' {t | t :: (e i).val ∈ T}
  have hr (i) : J.FinPositive (R i) := hT.2.2 _ (e i).property
  obtain ⟨Y,hY,hp⟩ := hs _ (bundles hr)
  have step (n i : ℕ) : ∃ u : Finset ℕ, ∃ m : ℕ, i ≤ n →
      (e m).val = u :: (e i).val ∧ (u : Set ℕ) ⊆ Y n ∧ u.Nonempty := by
    by_cases l : i ≤ n
    · obtain ⟨s,ms,sub⟩ := (hY n).2.2 i l
      have ne := ((hr i).1 _ ms).2
      obtain ⟨u,mu,rfl⟩ := ms
      obtain ⟨m,em⟩ := sur ⟨_,mu⟩
      exact ⟨u,m,fun _ => ⟨congrArg Subtype.val em,sub,ne⟩⟩
    exact ⟨∅,0,fun t => (l t).elim⟩
  choose u next move using step
  let f (n : ℕ) := (Finset.range (n+1)).sup (next n)
  obtain ⟨g,_,init,gap,pos⟩ := hs.sparse hj hp r f
  let a : ℕ → ℕ := Nat.rec r (fun n i => next (g n) i)
  have fit (n : ℕ) : a n ≤ g n := by
    induction n with
    | zero => exact init
    | succ n ih =>
      have le : next (g n) (a n) ≤ f (g n) :=
        Finset.le_sup (f := next (g n)) (Finset.mem_range.mpr (Nat.lt_succ_of_le ih))
      exact le.trans (gap n).le
  let x (n : ℕ) := u (g n) (a n)
  have path (n : ℕ) : history x n = (e (a n)).val := by
    induction n with
    | zero => exact (congrArg Subtype.val er).symm
    | succ n ih =>
      rw [history,ih]
      exact (move (g n) _ (fit n)).1.symm
  refine ⟨x,fun n => (path n).symm ▸ (e (a n)).property,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨(x n).finite_toSet,(move (g n) _ (fit n)).2.2⟩
  intro b hb
  obtain ⟨_,⟨n,rfl⟩,d⟩ := pos.2 _ hb
  exact ⟨_,mem_range_self n,d.mono_left (move (g n) _ (fit n)).2.1⟩

theorem finRamsey_iff_finSelective (hj : J.Admissible) : J.FinRamsey ↔ J.FinSelective :=
  ⟨FinRamsey.selective,fun h => h.ramsey hj⟩

end InfinitaryCombinatorics.SetIdeal
