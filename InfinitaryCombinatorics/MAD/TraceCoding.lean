import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Choose
import Mathlib.Topology.Constructions

/-!
# Coding Cantor space with finite trace extensions

Each node carries a centre in the given parameter set. A zero keeps the
centre and a one moves it to a trace containing the new block. At step
`k` we also protect coordinate `k`, so each output bit is decided by a
finite input prefix. No topology on the centres is required.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set

private structure TraceLevel (X : Type) (k : ℕ) where
  fixed : Set ℕ
  finite : fixed.Finite
  center : (Fin k → Bool) → X

variable {X : Type} {k : ℕ}

private def TraceLevel.read (s : TraceLevel X k) (b : ℕ → Bool) : X :=
  s.center (fun i => b i.val)

private structure TraceMove (D : X → Set ℕ) (P : ℕ → Set ℕ → Prop)
    (s : TraceLevel X k) (t : TraceLevel X (k+1)) (V : Set ℕ) : Prop where
  block : V.Finite ∧ V.Nonempty ∧ P k V
  fresh : Disjoint V s.fixed
  keep : s.fixed ⊆ t.fixed
  record : V ⊆ t.fixed
  pin : k ∈ t.fixed
  stay : ∀ b : ℕ → Bool, b k ≠ true → t.read b = s.read b
  agree : ∀ b, ∀ i ∈ s.fixed, i ∈ D (t.read b) ↔ i ∈ D (s.read b)
  code : ∀ b, ∀ i ∈ V, i ∈ D (t.read b) ↔ b k = true

/-- Once a coordinate is protected, every later centre gives the same bit. -/
private theorem trace_stable {D : X → Set ℕ} {P : ℕ → Set ℕ → Prop}
    {L : ∀ k, TraceLevel X k} {V : ℕ → Set ℕ}
    (edge : ∀ k, TraceMove D P (L k) (L (k+1)) (V k))
    (b : ℕ → Bool) {m n i : ℕ} (le : m ≤ n) (hi : i ∈ (L m).fixed) :
    i ∈ D ((L n).read b) ↔ i ∈ D ((L m).read b) := by
  have mono : Monotone (fun j => (L j).fixed) := monotone_nat_of_le_succ fun j => (edge j).keep
  induction n, le using Nat.le_induction with
  | base => rfl
  | succ n hn ih => exact ((edge n).agree b i (mono hn hi)).trans ih

/-- A simultaneous extension for each finite set of centres gives an
injective continuous code, with every finitely supported branch realized
by an actual centre. -/
theorem exists_trace_coding [Nonempty X] (D : X → Set ℕ) (P : ℕ → Set ℕ → Prop)
    (step : ∀ k : ℕ, ∀ E : Set ℕ, E.Finite → ∀ M : Set X, M.Finite → M.Nonempty →
      ∃ V : Set ℕ, V.Finite ∧ V.Nonempty ∧ Disjoint V E ∧ P k V ∧
        (∀ x ∈ M, Disjoint V (D x)) ∧
        ∀ x ∈ M, ∃ y : X, V ⊆ D y ∧ ∀ i ∈ E, (i ∈ D y ↔ i ∈ D x)) :
    ∃ (V : ℕ → Set ℕ) (Φ : (ℕ → Bool) → ℕ → Bool),
      (∀ k, (V k).Finite ∧ (V k).Nonempty ∧ P k (V k)) ∧
      Pairwise (fun k l => Disjoint (V k) (V l)) ∧
      Continuous Φ ∧ Function.Injective Φ ∧
      (∀ b k, ∀ i ∈ V k, Φ b i = b k) ∧
      ∀ b : ℕ → Bool, {k | b k = true}.Finite → ∃ x, {i | Φ b i = true} = D x := by
  classical
  have advance (k : ℕ) (s : TraceLevel X k) :
      ∃ (V : Set ℕ) (t : TraceLevel X (k+1)), TraceMove D P s t V := by
    obtain ⟨V,fin,ne,fresh,hp,miss,hit⟩ := step k s.fixed s.finite (range s.center)
      (finite_range _) (range_nonempty _)
    choose y inside same using fun z : Fin k → Bool => hit (s.center z) (mem_range_self z)
    let c (z : Fin (k+1) → Bool) :=
      if z (Fin.last k) = true then y (fun i => z i.castSucc) else s.center (fun i => z i.castSucc)
    let t : TraceLevel X (k+1) :=
      ⟨insert k (s.fixed ∪ V),(s.finite.union fin).insert k,c⟩
    have act (b : ℕ → Bool) :
        t.read b = if b k = true then y (fun i => b i.val) else s.read b := rfl
    refine ⟨V,t,⟨fin,ne,hp⟩,fresh,fun _ hi => mem_insert_of_mem _ (Or.inl hi),
      fun _ hi => mem_insert_of_mem _ (Or.inr hi),mem_insert _ _,?_,?_,?_⟩
    · intro b hb
      rw [act,ite_eq_right hb]
    · intro b i hi
      rw [act]
      split
      · exact same (fun j => b j.val) i hi
      · rfl
    intro b i hi
    by_cases hb : b k = true
    · rw [act,ite_eq_left hb]
      exact iff_of_true (inside (fun j => b j.val) hi) hb
    · rw [act,ite_eq_right hb]
      have dis := miss (s.read b) (mem_range_self (f := s.center) (fun j => b j.val))
      exact iff_of_false (disjoint_left.mp dis hi) hb
  choose W nextLevel spec using advance
  obtain ⟨x⟩ := ‹Nonempty X›
  let root : TraceLevel X 0 := ⟨∅,finite_empty,fun _ => x⟩
  let L : ∀ k, TraceLevel X k := Nat.rec (motive := TraceLevel X) root nextLevel
  let V (k : ℕ) := W k (L k)
  have edge (k) : TraceMove D P (L k) (L (k+1)) (V k) := spec k (L k)
  have mono : Monotone (fun k => (L k).fixed) := monotone_nat_of_le_succ fun k => (edge k).keep
  have dis (k l : ℕ) (lt : k < l) : Disjoint (V k) (V l) :=
    ((edge l).fresh.mono_right ((edge k).record.trans (mono (Nat.succ_le_of_lt lt)))).symm
  let Φ (b : ℕ → Bool) (i : ℕ) := decide (i ∈ D ((L (i+1)).read b))
  have read (b : ℕ → Bool) (i m : ℕ) (hi : i ∈ (L m).fixed) :
      Φ b i = true ↔ i ∈ D ((L m).read b) := by
    simp only [Φ,decide_eq_true_eq]
    rcases le_total (i+1) m with le | le
    · exact (trace_stable edge b le (edge i).pin).symm
    exact trace_stable edge b le hi
  have code (b : ℕ → Bool) (k : ℕ) (i : ℕ) (hi : i ∈ V k) : Φ b i = b k :=
    Bool.eq_iff_iff.mpr ((read b i (k+1) ((edge k).record hi)).trans ((edge k).code b i hi))
  refine ⟨V,Φ,fun k => (edge k).block,?_,?_,?_,code,?_⟩
  · intro k l ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact dis k l lt
    exact (dis l k gt).symm
  · refine continuous_pi fun i => ?_
    let bit (z : Fin (i+1) → Bool) := decide (i ∈ D ((L (i+1)).center z))
    have prefixCont : Continuous (fun (b : ℕ → Bool) (j : Fin (i+1)) => b j.val) :=
      continuous_pi fun j => continuous_apply j.val
    exact (show Continuous bit from continuous_of_discreteTopology).comp prefixCont
  · intro b c eq
    funext k
    obtain ⟨i,hi⟩ := (edge k).block.2.1
    exact (code b k i hi).symm.trans ((congrFun eq i).trans (code c k i hi))
  intro b hb
  obtain ⟨N,up⟩ := hb.bddAbove
  have freeze (n : ℕ) (hn : N+1 ≤ n) : (L n).read b = (L (N+1)).read b := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have off : b n ≠ true := fun hit => (not_le_of_gt (show N < n from hn))
        (up (show n ∈ {k | b k = true} from hit))
      exact ((edge n).stay b off).trans ih
  refine ⟨(L (N+1)).read b,?_⟩
  ext i
  have hi : i ∈ (L (max (i+1) (N+1))).fixed := mono (le_max_left _ _) (edge i).pin
  exact (read b i _ hi).trans (by rw [freeze _ (le_max_right (i+1) (N+1))])

end InfinitaryCombinatorics.MADTheory
