import InfinitaryCombinatorics.Forcing.HappyProper
import InfinitaryCombinatorics.Forcing.MadMathias

/-!
# Properness does not identify the two MAD reservoir orders

The positive-reservoir restriction has continuum-sized antichains below
every condition, even among pure extensions. The old dual-filter order
is ccc. Use the same AD family in both statements. The width argument
is a direct application of the happy diagonal and the positive splitting
theorem, not an iteration claim.
-/
namespace InfinitaryCombinatorics.Forcing.HappyMathias

open Set SetIdeal Invariants MADTheory Cardinal

variable {J : SetIdeal ℕ} {A : Set (Set ℕ)}

private theorem diagonal_tail (hh : J.Happy) (f : ℕ → Set ℕ) (h : Antitone f)
    (pos : ∀ n, J.Positive (f n)) :
    ∃ x ⊆ f 0, J.Positive x ∧ ∀ n, (x \ f n).Finite := by
  obtain ⟨x,hx,xp,g⟩ := (happy_iff_diagonal hh.1).mp hh f h pos
  refine ⟨x,hx,xp,fun n => ?_⟩
  obtain ⟨i,m,l⟩ := (xp.infinite hh.1).exists_gt n
  refine (finite_Iic i).subset fun j u => ?_
  exact le_of_not_gt fun ij => u.2 (h l.le (g i m j u.1 ij))

/-- Positive pure reservoirs with pairwise finite intersections. -/
theorem reservoirs (hh : J.Happy)
    (split : ∀ x : Set ℕ, J.Positive x →
      ∃ y, J.Positive (x ∩ y) ∧ J.Positive (x \ y))
    {x : Set ℕ} (hx : J.Positive x) :
    ∃ F : (ℕ → Bool) → Set ℕ, (∀ z, F z ⊆ x ∧ J.Positive (F z)) ∧
      ∀ z w, z ≠ w → (F z ∩ F w).Finite := by
  let P := {u : Set ℕ // J.Positive u}
  choose side hl hr using fun u : P => split u.val u.property
  let step (u : P) : Bool → P
    | true => ⟨u.val ∩ side u,hl u⟩
    | false => ⟨u.val \ side u,hr u⟩
  have sub (u : P) (b : Bool) : (step u b).val ⊆ u.val := by
    cases b <;> exact fun i m => m.1
  have apart (u : P) (b d : Bool) (h : b ≠ d) :
      Disjoint (step u b).val (step u d).val := by
    cases b <;> cases d
    · exact (h rfl).elim
    · exact Set.disjoint_left.mpr fun _ i j => i.2 j.2
    · exact Set.disjoint_left.mpr fun _ i j => j.2 i.2
    exact (h rfl).elim
  let a (z : ℕ → Bool) (n : ℕ) : P := Nat.rec ⟨x,hx⟩ (fun i u => step u (z i)) n
  have anti (z) : Antitone (fun i => (a z i).val) :=
    antitone_nat_of_succ_le fun i => sub (a z i) (z i)
  choose F inc pos small using fun z => diagonal_tail hh _ (anti z) (fun i => (a z i).property)
  refine ⟨F,fun z => ⟨inc z,pos z⟩,?_⟩
  intro z w ne
  have either (i : ℕ) : a z i = a w i ∨ Disjoint (a z i).val (a w i).val := by
    induction i with
    | zero => exact .inl rfl
    | succ i ih =>
      change step (a z i) (z i) = step (a w i) (w i) ∨
        Disjoint (step (a z i) (z i)).val (step (a w i) (w i)).val
      rcases ih with e | d
      · rw [e]
        by_cases b : z i = w i
        · exact .inl (by rw [b])
        exact .inr (apart _ _ _ b)
      exact .inr (d.mono (sub _ _) (sub _ _))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have dis : Disjoint (a z (i+1)).val (a w (i+1)).val := by
    change Disjoint (step (a z i) (z i)).val (step (a w i) (w i)).val
    rcases either i with e | d
    · rw [e]
      exact apart _ _ _ hi
    exact d.mono (sub _ _) (sub _ _)
  refine ((small z (i+1)).union (small w (i+1))).subset ?_
  intro n m
  by_cases b : n ∈ (a z (i+1)).val
  · exact Or.inr ⟨m.2,Set.disjoint_left.mp dis b⟩
  exact Or.inl ⟨m.1,b⟩

theorem pure_antichain (ha : R0.AlmostDisjoint A) (p : Condition (generatedIdeal A)) :
    ∃ S : Set (Condition (generatedIdeal A)), #S = 𝔠 ∧
      (∀ q ∈ S, q ≤ p ∧ q.val.stem = p.val.stem) ∧
      S.Pairwise (fun r t => ¬ Compatible r t) := by
  have hh := generated_happy ha
  obtain ⟨F,hF,hfin⟩ := reservoirs hh (fun x hp => by
    obtain ⟨u,_,l,r⟩ := positive_of_omega omegaSplitting_univ _ ha.2 x hp
    exact ⟨u,l,r⟩) p.property
  let q (z : ℕ → Bool) : Condition (generatedIdeal A) :=
    ⟨⟨p.val.stem,F z,(hF z).2.infinite hh.1,
      fun i m j n => p.val.later i m j ((hF z).1 n)⟩,(hF z).2⟩
  have anti (z w) (ne : z ≠ w) : ¬ Compatible (q z) (q w) := by
    rintro ⟨r,l,h⟩
    exact r.val.inf ((hfin z w ne).subset fun _ n => ⟨l.2.1 n,h.2.1 n⟩)
  have inj : Function.Injective q := by
    intro z w e
    by_contra ne
    exact anti z w ne ⟨q z,le_rfl,le_of_eq e⟩
  refine ⟨range q,?_,?_,?_⟩
  · rw [mk_range_eq q inj,mk_arrow,lift_id,mk_bool,mk_nat,lift_id,two_power_aleph0]
  · rintro _ ⟨z,rfl⟩
    exact ⟨⟨Finset.Subset.refl _,(hF z).1,fun _ m n => (n m).elim⟩,rfl⟩
  · rintro _ ⟨z,rfl⟩ _ ⟨w,rfl⟩ h
    exact anti z w (fun g => h (congrArg q g))

theorem proper_not_ccc (ha : R0.AlmostDisjoint A) :
    ProperOnClub (Condition (generatedIdeal A)) ∧ ¬ CCC (Condition (generatedIdeal A)) := by
  have hh := generated_happy ha
  refine ⟨properOnClub hh,fun h => ?_⟩
  let p : Condition (generatedIdeal A) := ⟨⟨∅,univ,infinite_univ,by simp⟩,hh.1.1⟩
  obtain ⟨S,eq,_,g⟩ := pure_antichain ha p
  exact (le_aleph0_iff_set_countable.mpr (h S g)).not_gt
    (by rw [eq]; exact aleph0_lt_continuum)

end InfinitaryCombinatorics.Forcing.HappyMathias
