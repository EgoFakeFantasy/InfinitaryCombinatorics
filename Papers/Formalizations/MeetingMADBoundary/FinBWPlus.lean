import Formalizations.MeetingMADBoundary.FinBW

namespace Formalizations.MeetingMADBoundary
open Set Cardinal InfinitaryCombinatorics InfinitaryCombinatorics.Invariants
open InfinitaryCombinatorics.SetIdeal InfinitaryCombinatorics.Forcing

/-- Positive pseudointersections (P^+), not the weaker ordinary
finite-fiber weak P-ideal property. -/
def PositivePseudointersections (J : SetIdeal ℕ) : Prop :=
  ∀ A : ℕ → Set ℕ, Antitone A → (∀ n, Positive J (A n)) →
    ∃ R, Positive J R ∧ ∀ n, AlmostSubset R (A n)

def cantCell (Q : Set ℕ) (c : ℕ → Sacks.Space) (s : List Bool) : Set ℕ :=
  Q ∩ {n | PiNat.res (c n) s.length = s}

theorem cantCell_child_subset (Q : Set ℕ) (c : ℕ → Sacks.Space) (s : List Bool) (b : Bool) :
    cantCell Q c (b :: s) ⊆ cantCell Q c s := by
  rintro n ⟨hQ,he⟩
  change PiNat.res (c n) (b :: s).length = b :: s at he
  rw [List.length_cons,PiNat.res_succ] at he
  exact ⟨hQ,(List.cons.inj he).2⟩

theorem cantCell_partition (Q : Set ℕ) (c : ℕ → Sacks.Space) (s : List Bool) :
    cantCell Q c s = cantCell Q c (false :: s) ∪ cantCell Q c (true :: s) := by
  apply Subset.antisymm ?_ (union_subset (cantCell_child_subset Q c s false)
    (cantCell_child_subset Q c s true))
  rintro n ⟨hQ,he⟩
  change PiNat.res (c n) s.length = s at he
  cases hb : c n s.length
  · exact Or.inl ⟨hQ,by
      change PiNat.res (c n) (s.length+1) = false :: s
      rw [PiNat.res_succ,hb,he]⟩
  · exact Or.inr ⟨hQ,by
      change PiNat.res (c n) (s.length+1) = true :: s
      rw [PiNat.res_succ,hb,he]⟩

theorem positive_pseudointersections_hfinbw (J : SetIdeal ℕ) (hJ : Admissible J)
    (hp : PositivePseudointersections J) : HereditaryCantorFinBW J := by
  classical
  intro Q hQ c
  let Good := {s : List Bool // Positive J (cantCell Q c s)}
  have init : Positive J (cantCell Q c []) := by
    simpa [cantCell,PiNat.res_length] using hQ
  have step (s : Good) : ∃ b : Bool, Positive J (cantCell Q c (b :: s.val)) := by
    by_contra! h
    apply s.property
    rw [cantCell_partition]
    exact J.union_small (not_not.mp (h false)) (not_not.mp (h true))
  choose b hb using step
  let q : ℕ → Good := Nat.rec ⟨[],init⟩ (fun _ s => ⟨b s :: s.val,hb s⟩)
  let x : Sacks.Space := fun n => b (q n)
  have he (n : ℕ) : (q n).val = PiNat.res x n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [PiNat.res_succ]; exact congrArg (List.cons (x n)) ih
  let A (n : ℕ) := cantCell Q c (q n).val
  have hanti : Antitone A := antitone_nat_of_succ_le (fun n =>
    cantCell_child_subset Q c (q n).val (b (q n)))
  obtain ⟨R,hR,hsub⟩ := hp A hanti (fun n => (q n).property)
  have hsmall : (R \ Q).Finite := (hsub 0).subset (fun _ hz =>
    ⟨hz.1,fun h => hz.2 h.1⟩)
  have hRQ : Positive J (R ∩ Q) := by
    intro hj
    apply hR
    exact J.subset_small (J.union_small hj (hJ.finite_small hsmall)) (fun n hn => by
      by_cases h : n ∈ Q
      · exact Or.inl ⟨hn,h⟩
      · exact Or.inr ⟨hn,h⟩)
  refine ⟨R ∩ Q,inter_subset_right,hRQ,x,?_⟩
  intro k
  have hk := hsub k
  change AlmostSubset R (cantCell Q c (q k).val) at hk
  rw [he] at hk
  apply hk.subset
  intro n hn
  refine ⟨hn.1.1,?_⟩
  intro h
  exact hn.2 (by
    have hv := h.2
    rw [PiNat.res_length] at hv
    exact hv)

/-- Equality modulo the source ideal, not merely modulo finite. -/
def IdealEq (J : SetIdeal ℕ) (A B : Set ℕ) : Prop :=
  J.Small (· ∈ (A \ B)) ∧ J.Small (· ∈ (B \ A))

namespace IdealEq

theorem symm {J : SetIdeal ℕ} {A B : Set ℕ} (h : IdealEq J A B) : IdealEq J B A :=
  ⟨h.2,h.1⟩

theorem trans {J : SetIdeal ℕ} {A B C : Set ℕ} (h : IdealEq J A B) (k : IdealEq J B C) :
    IdealEq J A C := by
  constructor
  · exact J.subset_small (J.union_small h.1 k.1) (fun x hx => by
      by_cases hh : x ∈ B
      · exact Or.inr ⟨hh,hx.2⟩
      · exact Or.inl ⟨hx.1,hh⟩)
  · exact J.subset_small (J.union_small k.2 h.2) (fun x hx => by
      by_cases hh : x ∈ B
      · exact Or.inr ⟨hh,hx.2⟩
      · exact Or.inl ⟨hx.1,hh⟩)

theorem inter_right {J : SetIdeal ℕ} {A B : Set ℕ}
    (h : IdealEq J A B) (V : Set ℕ) : IdealEq J (A ∩ V) (B ∩ V) :=
  ⟨J.subset_small h.1 (fun _ hx => ⟨hx.1.1,fun hh => hx.2 ⟨hh,hx.1.2⟩⟩),
    J.subset_small h.2 (fun _ hx => ⟨hx.1.1,fun hh => hx.2 ⟨hh,hx.1.2⟩⟩)⟩

theorem diff_small {J : SetIdeal ℕ} {A B V : Set ℕ} (h : IdealEq J A B)
    (hs : J.Small (· ∈ (B \ V))) : J.Small (· ∈ (A \ V)) :=
  J.subset_small (J.union_small h.1 hs) (fun x hx => by
    by_cases hb : x ∈ B
    · exact Or.inr ⟨hb,hx.2⟩
    · exact Or.inl ⟨hx.1,hb⟩)

end IdealEq

/-- At an ordinary nofork coordinate the current J-held domain has
only a J-small pullback opposite, even after preceding unique-side
J errors. Thus no new genuine J split can occur there. -/
theorem ordinary_nofork_transfer (J : SetIdeal ℕ) (hJ : Admissible J)
    {f : ℕ → ℕ} (inj : Function.Injective f) {Q A Y V : Set ℕ}
    (hA : IdealEq J A (Q ∩ f ⁻¹' Y)) (hfin : (Y \ V).Finite) :
    J.Small (· ∈ (A \ f ⁻¹' V)) := by
  have hpre : (f ⁻¹' (Y \ V)).Finite := hfin.preimage inj.injOn
  exact hA.diff_small (J.subset_small (hJ.finite_small hpre)
    (fun _ hx => ⟨hx.1.2,hx.2⟩))

/-- Both-positive ordinary fork: intersect the current J-held domain
with the chosen side, preserving equality modulo J with the new
ordinary cell's pullback. -/
theorem fork_both_update (J : SetIdeal ℕ) {f : ℕ → ℕ} {Q A Y V : Set ℕ}
    (hA : IdealEq J A (Q ∩ f ⁻¹' Y)) :
    IdealEq J (A ∩ f ⁻¹' V) (Q ∩ f ⁻¹' (Y ∩ V)) := by
  have h := hA.inter_right (f ⁻¹' V)
  simpa only [preimage_inter,inter_assoc] using h

/-- Unique-positive fork: do not intersect the current J-held domain.
The opposite is J-small, so the same equality-mod-J invariant holds
with the new ordinary cell. Only a finite union of errors is used. -/
theorem fork_unique_update (J : SetIdeal ℕ) {f : ℕ → ℕ} {Q A Y V : Set ℕ}
    (hA : IdealEq J A (Q ∩ f ⁻¹' Y))
    (hsmall : J.Small (· ∈ (A \ f ⁻¹' V))) :
    IdealEq J A (Q ∩ f ⁻¹' (Y ∩ V)) := by
  have h : IdealEq J A (A ∩ f ⁻¹' V) := by
    refine ⟨J.subset_small hsmall (fun _ hx => ⟨hx.1,fun hh => hx.2 ⟨hx.1,hh⟩⟩),?_⟩
    exact J.subset_small J.empty_small (fun _ hx => (hx.2 hx.1.1).elim)
  exact h.trans (fork_both_update J hA)

end Formalizations.MeetingMADBoundary
