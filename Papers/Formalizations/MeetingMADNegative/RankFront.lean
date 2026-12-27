import Formalizations.MeetingMADNegative.RichMinimum

/-!
# Rank-front construction for minimum-budget rich trees

This is the combinatorial rank step of the budgeted dense-front lemma.
The stop predicate represents an actual available pure subtree with the
required density and budget receipt. A density hypothesis for SAME-cost
prunings yields a well-founded simultaneous front, not just individual
extensions. Applying the result to an ambient forcing still requires the
actual dense/pure-subtree receipts.
-/
namespace Formalizations.MeetingMADNegative

open Filter

abbrev Packet := Finset ℕ
abbrev Node := List Packet

def child (t : Node) (Q : Packet) : Node := t ++ [Q]

/-- Reachability in a tree presented by its literal successor sets. -/
inductive Reach (S : Node → Set Packet) (root : Node) : Node → Prop
  | root : Reach S root root
  | next {t : Node} {Q : Packet} :
      Reach S root t → Q ∈ S t → Reach S root (child t Q)

theorem Reach.mono {S S' : Node → Set Packet} {root t : Node}
    (h : Reach S' root t) (hsub : ∀ t, S' t ⊆ S t) : Reach S root t := by
  induction h with
  | root => exact Reach.root
  | next h hx ih => exact Reach.next ih (hsub _ hx)

/-- A front tree is intrinsically well-founded: each nonterminal node
keeps a genuine rich successor set at the specified original minimum
budget. All terminal nodes meet the actual stop predicate. -/
inductive FrontWitness (U : Ultrafilter ℕ) (E : Set (Set ℕ))
    (k r : Node → ℕ) (S : Node → Set Packet) (A : Node → Prop) :
    Node → Type
  | stop {t : Node} : A t → FrontWitness U E k r S A t
  | split {t : Node} (R : Set Packet) :
      R ⊆ S t → MinRichAt U E (k t) (r t) R →
      (∀ Q : R, FrontWitness U E k r S A (child t Q)) →
      FrontWitness U E k r S A t

def HasFront (U : Ultrafilter ℕ) (E : Set (Set ℕ))
    (k r : Node → ℕ) (S : Node → Set Packet) (A : Node → Prop) (t : Node) : Prop :=
  Nonempty (FrontWitness U E k r S A t)

/-- Any branch offered to a well-founded front either hits a valid stop
or leaves its allowed literal successors at a finite level. This avoids
assuming the selected rank front is well-founded by fiat. -/
inductive FrontOutcome {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k r : Node → ℕ} {S : Node → Set Packet} {A : Node → Prop} :
    {t : Node} → FrontWitness U E k r S A t →
      (ℕ → Packet) → ℕ → Bool → Prop
  | stop {t : Node} {b : ℕ → Packet} {ha : A t} :
      FrontOutcome (FrontWitness.stop ha) b 0 true
  | reject {t : Node} {R : Set Packet} {hsub : R ⊆ S t}
      {hr : MinRichAt U E (k t) (r t) R}
      {W : ∀ Q : R, FrontWitness U E k r S A (child t Q)}
      {b : ℕ → Packet} (h : b 0 ∉ R) :
      FrontOutcome (FrontWitness.split R hsub hr W) b 0 false
  | step {t : Node} {R : Set Packet} {hsub : R ⊆ S t}
      {hr : MinRichAt U E (k t) (r t) R}
      {W : ∀ Q : R, FrontWitness U E k r S A (child t Q)}
      {b : ℕ → Packet} {i : ℕ} {v : Bool}
      (h : b 0 ∈ R)
      (ho : FrontOutcome (W ⟨b 0,h⟩) (fun n => b (n+1)) i v) :
      FrontOutcome (FrontWitness.split R hsub hr W) b (i+1) v

theorem FrontWitness.finite_outcome {U : Ultrafilter ℕ} {E : Set (Set ℕ)}
    {k r : Node → ℕ} {S : Node → Set Packet} {A : Node → Prop}
    {t : Node} (W : FrontWitness U E k r S A t) (b : ℕ → Packet) :
    ∃ i v, FrontOutcome W b i v := by
  classical
  induction W generalizing b with
  | stop ha => exact ⟨0,true,FrontOutcome.stop⟩
  | split R hsub hr W ih =>
      by_cases h : b 0 ∈ R
      · obtain ⟨i,v,hout⟩ := ih ⟨b 0,h⟩ (fun n => b (n+1))
        exact ⟨i+1,v,FrontOutcome.step h hout⟩
      · exact ⟨0,false,FrontOutcome.reject h⟩

/-- Actual same-minimum-cost prunings cannot avoid all stop nodes if the
stops are dense there. The proof removes every ranked child and uses the
remaining rich successor cell to build the contradiction. -/
theorem front_of_same_budget_density (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    (E : Set (Set ℕ)) (k r : Node → ℕ) (S : Node → Set Packet)
    (A : Node → Prop) (root : Node)
    (whole : ∀ t, Reach S root t → MinRichAt U E (k t) (r t) (S t))
    (dense : ∀ S' : Node → Set Packet,
      (∀ t, S' t ⊆ S t) →
      (∀ t, Reach S' root t → MinRichAt U E (k t) (r t) (S' t)) →
      ∃ t, Reach S' root t ∧ A t) :
    HasFront U E k r S A root := by
  classical
  let F := HasFront U E k r S A
  by_contra hn
  let B : Node → Set Packet := fun t => {Q ∈ S t | ¬ F (child t Q)}
  have hsub : ∀ t, B t ⊆ S t := fun t _ h => h.1
  have hbad : ∀ t, Reach B root t → ¬ F t := by
    intro t ht
    cases ht with
    | root => exact hn
    | next ht hQ => exact hQ.2
  have hrich : ∀ t, Reach B root t → MinRichAt U E (k t) (r t) (B t) := by
    intro t ht
    let D : Set Packet := {Q | F (child t Q)}
    rcases minRich_same_budget_split U hu hs (whole t (ht.mono hsub)) D with h | h
    · have hfront : F t := by
        apply Nonempty.intro
        exact FrontWitness.split (S t ∩ D) Set.inter_subset_left h
          (fun Q => Classical.choice Q.property.2)
      exact False.elim (hbad t ht hfront)
    · exact h
  obtain ⟨t,ht,ha⟩ := dense B hsub hrich
  exact hbad t ht ⟨FrontWitness.stop ha⟩

/-- The finite-valued version homogenizes the *actual* leaf values while
preserving the original minimum anchor budget at every pre-front node. -/
theorem FrontWitness.homogeneous_value {U : Ultrafilter ℕ}
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    {E : Set (Set ℕ)} {k r : Node → ℕ} {S : Node → Set Packet}
    {α : Type*} [Finite α] [Nonempty α]
    (A : α → Node → Prop)
    {t : Node} (W : FrontWitness U E k r S (fun t => ∃ v, A v t) t) :
    ∃ v, Nonempty (FrontWitness U E k r S (A v) t) := by
  classical
  induction W with
  | stop h =>
      obtain ⟨v,hv⟩ := h
      exact ⟨v,⟨FrontWitness.stop hv⟩⟩
  | @split t R hsub hR W ih =>
      choose v hv using ih
      let color : Packet → α := fun Q =>
        if h : Q ∈ R then v ⟨Q,h⟩ else Classical.choice inferInstance
      obtain ⟨a,ha⟩ := minRich_same_budget_color U hu hs hR color
      let R' : Set Packet := {Q ∈ R | color Q = a}
      have hRsub : R' ⊆ S t := fun Q h => hsub h.1
      refine ⟨a,⟨FrontWitness.split R' hRsub ha (fun Q => ?_)⟩⟩
      have hQ := hv ⟨Q.val,Q.property.1⟩
      have he : v ⟨Q.val,Q.property.1⟩ = a := by
        have hh : color Q.val = a := Q.property.2
        unfold color at hh
        rwa [dite_eq_left Q.property.1] at hh
      exact Classical.choice (he ▸ hQ)

#print axioms FrontWitness.finite_outcome
#print axioms front_of_same_budget_density
#print axioms FrontWitness.homogeneous_value

end Formalizations.MeetingMADNegative
