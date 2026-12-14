import InfinitaryCombinatorics.Forcing.Master

/-! Monotone finite approximations inside a club of traces.
The finite parameters may live on an unrelated ground set. -/
namespace InfinitaryCombinatorics.Forcing
open Set

variable {X P : Type}

theorem countable_finsets {A : Set X} (c : A.Countable) :
    {s : Finset X | (s : Set X) ⊆ A}.Countable := by
  have h := (countable_setOf_finite_subset c).preimage (f := fun s : Finset X => (s : Set X))
    Finset.coe_injective
  apply h.mono
  intro s hs
  exact ⟨s.finite_toSet,hs⟩

/-- Includes the empty set A. -/
theorem exhaust {A : Set X} (c : A.Countable) :
    ∃ a : ℕ → Finset X, Monotone a ∧ (∀ n, (a n : Set X) ⊆ A) ∧
      ∀ s : Finset X, (s : Set X) ⊆ A → ∃ n, s ⊆ a n := by
  classical
  let T := {s : Finset X | (s : Set X) ⊆ A}
  haveI : Countable T := (countable_finsets c).to_subtype
  haveI : Nonempty T := ⟨⟨∅,by change ((∅ : Finset X) : Set X) ⊆ A; simp⟩⟩
  obtain ⟨f,sur⟩ := exists_surjective_nat T
  let a (n : ℕ) := (Finset.range n).biUnion (fun i => (f i).val)
  refine ⟨a,?_,?_,?_⟩
  · intro i j le x hx
    obtain ⟨k,hk,h⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨k,Finset.range_mono le hk,h⟩
  · intro n x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact (f i).property hi
  intro s hs
  obtain ⟨i,hi⟩ := sur ⟨s,hs⟩
  refine ⟨i+1,fun x hx => Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_self i),?_⟩⟩
  change x ∈ (f i).val
  rw [hi]
  exact hx

theorem ClubTraces.hull {C : Set P → Set (Set P) → Prop} (club : ClubTraces C)
    (A : Finset X → Set P) (small : ∀ s, (A s).Countable) (D : Finset X → ℕ → Set P) :
    ∃ (M : Finset X → Set P) (E : Finset X → Set (Set P)),
      Monotone M ∧ Monotone E ∧
      ∀ s, C (M s) (E s) ∧ A s ⊆ M s ∧ ∀ n, D s n ∈ E s := by
  classical
  let Z := {z : Set P × Set (Set P) // C z.1 z.2}
  have step (s : Finset X) (prev : ∀ t : Finset X, t ⊂ s → Z) :
      ∃ z : Z, A s ⊆ z.val.1 ∧ (∀ n, D s n ∈ z.val.2) ∧
        ∀ t h, (prev t h).val ≤ z.val := by
    let I := {t : Finset X // t ⊂ s}
    let f (i : I) := prev i.val i.property
    haveI : Countable I := ((countable_finsets s.finite_toSet.countable).mono
      (show {t : Finset X | t ⊂ s} ⊆ {t : Finset X | (t : Set X) ⊆ s} from
        fun t ht => Finset.coe_subset.mpr (show t ⊂ s from ht).1)).to_subtype
    have cm := countable_iUnion fun i => (club.1 _ _ (f i).property).1
    have ce := countable_iUnion fun i => (club.1 _ _ (f i).property).2
    obtain ⟨M,E,l,r,c⟩ := club.2.1 _ ((small s).union cm) _ ((countable_range (D s)).union ce)
    refine ⟨⟨(M,E),c⟩,fun _ h => l (Or.inl h),fun n => r (Or.inl (mem_range_self n)),fun t h => ?_⟩
    exact ⟨fun _ ha => l (Or.inr (mem_iUnion.mpr ⟨⟨t,h⟩,ha⟩)),
      fun _ ha => r (Or.inr (mem_iUnion.mpr ⟨⟨t,h⟩,ha⟩))⟩
  choose extendHull inside hit ext using step
  let z (s : Finset X) : Z := Finset.strongInductionOn (p := fun _ => Z) s extendHull
  have eq (s) : z s = extendHull s (fun t _ => z t) := Finset.strongInductionOn_eq (p := fun _ => Z) s extendHull
  have mono : Monotone (fun s => (z s).val) := by
    intro s t h
    rcases h.eq_or_lt with e|lt
    · exact (congrArg (fun u => (z u).val) e).le
    change (z s).val ≤ (z t).val
    rw [eq t]
    exact ext t (fun u _ => z u) s lt
  refine ⟨fun s => (z s).val.1,fun s => (z s).val.2,fun _ _ h => (mono h).1,
    fun _ _ h => (mono h).2,fun s => ⟨(z s).property,?_⟩⟩
  change A s ⊆ (z s).val.1 ∧ ∀ n, D s n ∈ (z s).val.2
  rw [eq]
  exact ⟨inside _ _,hit _ _⟩


end InfinitaryCombinatorics.Forcing
