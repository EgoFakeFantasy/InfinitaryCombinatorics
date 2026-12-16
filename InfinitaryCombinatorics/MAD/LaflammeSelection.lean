import InfinitaryCombinatorics.MAD.LaflammeGame
import InfinitaryCombinatorics.Filters.Borel

/-!
# Finite replies versus an Fσ separator

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, Propositions
11(2), 12, Corollary 13 and the combinatorial part of Theorem 14.
Use a countable subtree of replies even when the strategy sees all
past moves, not just their lengths. No determinacy theorem is assumed
in either characterization of a player's winning strategies.
-/

namespace InfinitaryCombinatorics.SetIdeal.Laflamme
open Set
variable {J : SetIdeal ℕ}

/-- If II can win, the countable simultaneous selection property fails.
The chosen small moves representing the same reply may depend on the
whole history. A legal empty reply is handled by singleton padding. -/
theorem not_second_of_ss (hj : J.IsProper) (hs : ShelahSteprans J) :
    ¬ SecondWins J := by
  classical
  rintro ⟨g,hg,hwin⟩
  have move : ∀ h : List (Move J), ∀ s : Finset ℕ, ∃ a : Move J,
      (∃ b : Move J, g h b ⊆ s) → g h a ⊆ s := by
    intro h s
    by_cases hex : ∃ b : Move J, g h b ⊆ s
    · exact hex.imp fun _ h' _ => h'
    · exact ⟨⟨∅,J.empty_small⟩,fun h' => False.elim (hex h')⟩
  choose put hput using move
  let lift : List (Finset ℕ) → List (Move J) :=
    List.rec [] (fun s _ h => put h s :: h)
  let F (l : List (Finset ℕ)) : Set (Set ℕ) :=
    {u | u.Finite ∧ u.Nonempty ∧ ∃ a : Move J, (g (lift l) a : Set ℕ) ⊆ u}
  have hF (l : List (Finset ℕ)) : FinPositive J (F l) := by
    refine ⟨fun s h => ⟨h.1,h.2.1⟩,fun b hb => ?_⟩
    have h : ¬ ∀ x, x ∈ b := fun h => hj (J.subset_small hb (fun x _ => h x))
    obtain ⟨x,hx⟩ := not_forall.mp h
    let a : Move J := ⟨b,hb⟩
    refine ⟨insert x (g (lift l) a : Set ℕ),⟨(g (lift l) a).finite_toSet.insert x,
      ⟨x,Or.inl rfl⟩,a,subset_insert _ _⟩,?_⟩
    exact Set.disjoint_left.mpr fun y hy h' => hy.elim
      (fun he => hx (he ▸ h')) fun hm => Set.disjoint_left.mp (hg _ a) hm h'
  obtain ⟨b,hb,hsb⟩ := hs.select F hF
  have chooseStep (l : List (Finset ℕ)) : ∃ s : Finset ℕ,
      (g (lift l) (put (lift l) s) : Set ℕ) ⊆ b := by
    obtain ⟨u,⟨hu,_,a,ha⟩,hub⟩ := hsb l
    refine ⟨hu.toFinset,fun x hx => hub (hu.mem_toFinset.mp ?_)⟩
    exact hput _ _ ⟨a,fun i hi => hu.mem_toFinset.mpr (ha hi)⟩ hx
  choose k hk using chooseStep
  let l (n : ℕ) := Nat.rec (motive := fun _ => List (Finset ℕ))
    [] (fun _ t => k t :: t) n
  let x (n : ℕ) := put (lift (l n)) (k (l n))
  have hist (n : ℕ) : past x n = lift (l n) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [past,ih]
  apply hwin x
  exact J.subset_small hb (iUnion_subset fun n => by rw [hist]; exact hk (l n))

/-- Separation in the actual Cantor topology. -/
def Separated (J : SetIdeal ℕ) : Prop :=
  ∃ C : ℕ → Set (ℕ → Bool), (∀ n, IsClosed (C n)) ∧ codes J ⊆ ⋃ n, C n ∧
    ∀ x ∈ ⋃ n, C n, ¬ J.Small (· ∈ {i | x i ≠ true})

/-- A counterexample on finite blocks directly gives the separator.
Require that every block contained in x be included in a bounded prefix. -/
theorem separated_of_not_ss (hj : Admissible J) (hn : ¬ ShelahSteprans J) :
    Separated J := by
  classical
  unfold ShelahSteprans at hn
  push Not at hn
  obtain ⟨F,hF,hbad⟩ := hn
  let C (n : ℕ) : Set (ℕ → Bool) :=
    {x | ∀ s ∈ F, s ⊆ {i | x i = true} → s ⊆ Iic n}
  have closed (n : ℕ) : IsClosed (C n) := by
    have eq : C n = ⋂ s ∈ F, ⋂ _ : ¬ s ⊆ Iic n,
        {x : ℕ → Bool | ∀ i ∈ s, x i = true}ᶜ := by
      ext x
      simp only [C,mem_setOf_eq,mem_iInter,mem_compl_iff]
      exact ⟨fun hx s hs hn' h => hn' (hx s hs h),fun hx s hs h =>
        by_contra fun h' => hx s hs h' h⟩
    rw [eq]
    refine isClosed_iInter fun s => isClosed_iInter fun hs => isClosed_iInter fun _ => ?_
    have eq' : {x : ℕ → Bool | ∀ i ∈ s, x i = true} =
        ⋂ i ∈ s, {x : ℕ → Bool | x i = true} := by ext; simp
    rw [eq']
    exact ((hF.1 s hs).1.isOpen_biInter fun i _ =>
      (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply i)).isClosed_compl
  refine ⟨C,closed,?_,?_⟩
  · intro x hx
    have small : {s ∈ F | s ⊆ {i | x i = true}}.Finite := hbad _ hx
    obtain ⟨n,hn'⟩ := (small.sUnion fun s hs => (hF.1 s hs.1).1).bddAbove
    exact mem_iUnion.mpr ⟨n,fun s hs hsub =>
      (subset_sUnion_of_mem (show s ∈ {t ∈ F | t ⊆ {i | x i = true}} from ⟨hs,hsub⟩)).trans
        (show _ ⊆ Iic n from hn')⟩
  · intro x hx hsmall
    obtain ⟨n,hc⟩ := mem_iUnion.mp hx
    obtain ⟨s,hs,hd⟩ := hF.2 ({i | x i ≠ true} ∪ Iic n) (J.union_small hsmall (hj.finite_small (finite_Iic n)))
    have sub := hc s hs (fun i hi => by_contra fun h' =>
      Set.disjoint_left.mp hd hi (Or.inl h'))
    obtain ⟨i,hi⟩ := (hF.1 s hs).2
    exact Set.disjoint_left.mp hd hi (Or.inr (sub hi))

/-- Compactness of each closed piece suffices for a Markov strategy:
it chooses a finite set of allowed coordinates that no member of that
piece can contain. The pieces need not be downward closed. -/
theorem markov_of_separated (hs : Separated J) :
    ∃ g : ℕ → Move J → Finset ℕ,
      (∀ n a, Disjoint (g n a : Set ℕ) a.val) ∧
      ∀ x : ℕ → Move J, Positive J (⋃ n, (g n (x n) : Set ℕ)) := by
  classical
  obtain ⟨C,hC,hsub,hdis⟩ := hs
  have step (n : ℕ) (a : Move J) : ∃ s : Finset ℕ, Disjoint (s : Set ℕ) a.val ∧
      ∀ x ∈ C n, ¬ (s : Set ℕ) ⊆ {i | x i = true} := by
    let U (i : ↥(a.valᶜ : Set ℕ)) := {x : ℕ → Bool | x i.val ≠ true}
    have ho (i : ↥(a.valᶜ : Set ℕ)) : IsOpen (U i) :=
      (isOpen_discrete {b : Bool | b ≠ true}).preimage
        (show Continuous (fun x : ℕ → Bool => x i.val) from continuous_apply _)
    have hcov : C n ⊆ ⋃ i, U i := by
      intro x hx
      by_contra hn
      apply hdis x (mem_iUnion.mpr ⟨n,hx⟩)
      exact J.subset_small a.property (fun i hi =>
        by_contra fun h => hn (mem_iUnion.mpr ⟨⟨i,h⟩,hi⟩))
    obtain ⟨F,hF⟩ := (hC n).isCompact.elim_finite_subcover U ho hcov
    refine ⟨F.image Subtype.val,Set.disjoint_left.mpr ?_,fun x hx h => ?_⟩
    · intro i hi ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact j.property ha
    · obtain ⟨j,hj,hx'⟩ := mem_iUnion₂.mp (hF hx)
      exact hx' (h (Finset.mem_image.mpr ⟨j,hj,rfl⟩))
  choose g hg hg' using step
  refine ⟨g,hg,fun x hx => ?_⟩
  let B := ⋃ n, (g n (x n) : Set ℕ)
  let y (i : ℕ) := decide (i ∈ B)
  have eq : {i | y i = true} = B := by ext; simp [y]
  have hm : y ∈ codes J := by
    change J.Small (· ∈ {i | y i = true})
    rwa [eq]
  obtain ⟨n,hn⟩ := mem_iUnion.mp (hsub hm)
  apply hg' n (x n) y hn
  rw [eq]
  exact subset_iUnion (fun i => (g i (x i) : Set ℕ)) n

theorem second_of_separated (hs : Separated J) : SecondWins J := by
  obtain ⟨g,hg,h⟩ := markov_of_separated hs
  exact ⟨fun l => g l.length,fun _ _ => hg _ _,fun x => by
    simpa only [past_length] using h x⟩

theorem second_iff_not_ss (hj : Admissible J) :
    SecondWins J ↔ ¬ ShelahSteprans J :=
  ⟨fun h hs => not_second_of_ss hj.1 hs h,
    fun h => second_of_separated (separated_of_not_ss hj h)⟩

theorem separated_iff_not_ss (hj : Admissible J) :
    Separated J ↔ ¬ ShelahSteprans J :=
  ⟨fun h => (second_iff_not_ss hj).mp (second_of_separated h),separated_of_not_ss hj⟩

/-- A full-information win for II can always be made Markov. -/
theorem second_iff_markov (hj : Admissible J) :
    SecondWins J ↔ ∃ g : ℕ → Move J → Finset ℕ,
      (∀ n a, Disjoint (g n a : Set ℕ) a.val) ∧
      ∀ x : ℕ → Move J, Positive J (⋃ n, (g n (x n) : Set ℕ)) := by
  refine ⟨fun h => markov_of_separated
    (separated_of_not_ss hj ((second_iff_not_ss hj).mp h)),?_⟩
  rintro ⟨g,hg,h⟩
  exact ⟨fun l => g l.length,fun _ _ => hg _ _,fun x => by
    simpa only [past_length] using h x⟩

/-- The exact interface for determinacy: the implication from the square
requires no descriptive set theory. No Borel determinacy axiom is added. -/
theorem determined_iff (hj : Admissible J) :
    Determined J ↔ (ShelahSteprans J ↔ Katetov finiteSquare J) := by
  rw [Determined,first_iff_finiteSquare hj,second_iff_not_ss hj]
  exact ⟨fun h => ⟨fun hs => h.resolve_right (not_not.mpr hs),
    fun h' => ss_of_not_weakP hj.1 (fun hw => hw.not_finiteSquare h')⟩,
    fun h => or_iff_not_imp_right.mpr fun hh => h.mp (not_not.mp hh)⟩

end InfinitaryCombinatorics.SetIdeal.Laflamme
