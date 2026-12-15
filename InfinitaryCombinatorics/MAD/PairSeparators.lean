import Mathlib.Order.Filter.Finite
import InfinitaryCombinatorics.MAD.PositiveDiagonal

/-!
# Countably many tests separating pairs of AD members

A positive-set substitute for the antichain selection used in
Guzmán, *There is a ⁺-Ramsey MAD family*, Lemmas 32–33 and
Proposition 34. The conclusion is orthogonality to all members,
not that the selected set is a tree antichain. Each test only
has to separate the particular ordered pairs assigned to it.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal PcfProject.Ideal

variable {A : Set (Set ℕ)} {s : Set ℕ}

/-- There are countably many tests; each ordered pair of distinct
members is separated by some test. No decision of *other* members is
required of that test. -/
def PairSeparators (A : Set (Set ℕ)) : Prop :=
  ∃ D : ℕ → Set ℕ, ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
    ∃ i, AlmostSubset a (D i) ∧ (b ∩ D i).Finite

namespace PairSeparators

/-- For any larger ideal and any positive start, cut away all but
at most one member by successive binary decisions. Remove the single
exceptional member at the start. -/
theorem descending (h : PairSeparators A) {J : SetIdeal ℕ}
    (hj : ∀ a ∈ A, J.Small (· ∈ a)) (hs : SetIdeal.Positive J s) :
    ∃ T : ℕ → Set ℕ, Antitone T ∧ (∀ n, T n ⊆ s) ∧
      (∀ n, SetIdeal.Positive J (T n)) ∧ ∀ a ∈ A, ∃ n, (T n ∩ a).Finite := by
  classical
  obtain ⟨D,hd⟩ := h
  obtain ⟨U,hu,hl,hm⟩ := (positive_iff_ultra J s).mp hs
  let V (n) := if U.Small (· ∈ D n) then (D n)ᶜ else D n
  have hv (n) : V n ∈ U.dual := by
    unfold V
    split
    · rw [mem_dual,compl_compl]
      assumption
    · exact (hu.small_or_compl_small _).resolve_left (by assumption)
  let W (n : ℕ) := {k | ∀ i < n, k ∈ V i}
  have hw (n) : W n ∈ U.dual :=
    (Filter.eventually_all_finite (finite_lt_nat n)).2 (fun i _ => hv i)
  have uni {a b} (ha : a ∈ A) (hb : b ∈ A)
      (hia : ∀ n, (W n ∩ a).Infinite) (hib : ∀ n, (W n ∩ b).Infinite) : a = b := by
    by_contra ne
    obtain ⟨i,hi,hf⟩ := hd a ha b hb ne
    by_cases e : U.Small (· ∈ D i)
    · apply hia (i+1)
      apply (show (a \ D i).Finite from hi).subset
      exact fun k hk => ⟨hk.2,by simpa only [V,if_pos e] using! hk.1 i (Nat.lt_succ_self _)⟩
    · apply hib (i+1)
      apply hf.subset
      exact fun k hk => ⟨hk.2,by simpa only [V,if_neg e] using hk.1 i (Nat.lt_succ_self _)⟩
  obtain ⟨b,hb,hcut⟩ : ∃ b : Set ℕ, J.Small (· ∈ b) ∧
      ∀ a ∈ A, (∀ n, (W n ∩ a).Infinite) → a = b := by
    by_cases e : ∃ b ∈ A, ∀ n, (W n ∩ b).Infinite
    · obtain ⟨b,hb,hin⟩ := e
      exact ⟨b,hj _ hb,fun _ ha hia => uni ha hb hia hin⟩
    exact ⟨∅,J.empty_small,fun _ ha hi => (e ⟨_,ha,hi⟩).elim⟩
  let T := fun n => (s \ b) ∩ W n
  refine ⟨T,?_,fun _ => inter_subset_left.trans diff_subset,?_,?_⟩
  · intro i j l k hk
    exact ⟨hk.1,fun m h => hk.2 m (h.trans_le l)⟩
  · intro n ht
    have hbc : bᶜ ∈ U.dual := by rw [mem_dual,compl_compl]; exact hl _ hb
    exact hu.not_small_and_compl_small (· ∈ T n)
      ⟨hl _ ht,Filter.inter_mem (Filter.inter_mem hm hbc) (hw n)⟩
  · intro a ha
    by_contra hn
    have e := hcut a ha (fun n => Infinite.mono (inter_subset_inter
      inter_subset_right Subset.rfl) (fun hf => hn ⟨n,hf⟩ : (T n ∩ a).Infinite))
    subst a
    exact hn ⟨0,finite_empty.subset fun _ h => h.1.1.2 h.2⟩

/-- A positive set has an infinite subset orthogonal to every member. -/
theorem thin (h : PairSeparators A) (hs : ¬ InIdeal A s) :
    ∃ b ⊆ s, b.Infinite ∧ b ∈ Orthogonal A := by
  obtain ⟨T,hm,hsub,hp,ha⟩ := h.descending (J := generatedIdeal A)
    (fun _ h => inIdeal_of_mem h) hs
  obtain ⟨b,hb,hq⟩ := diagonal_infinite hm (fun n finite => hp n (inIdeal_of_finite A finite))
  refine ⟨b ∩ T 0,inter_subset_right.trans (hsub 0),?_,?_⟩
  · intro hf
    exact hb (((show (b \ T 0).Finite from hq 0).union hf).subset (fun i hi => by
      by_cases e : i ∈ T 0
      · exact Or.inr ⟨hi,e⟩
      exact Or.inl ⟨hi,e⟩))
  · intro a ham
    obtain ⟨n,hn⟩ := ha a ham
    apply ((show (b \ T n).Finite from hq n).union hn).subset
    intro i hi
    by_cases e : i ∈ T n
    · exact Or.inr ⟨e,hi.2⟩
    exact Or.inl ⟨hi.1.1,e⟩

theorem nowhere (h : PairSeparators A) (ha : ADFamily A) : NowhereMAD A :=
  ⟨ha,fun _ hs => h.thin hs⟩

/-- Small if infinitely many positive traces are impossible. -/
def rowIdeal (A : Set (Set ℕ)) (Y : ℕ → Set ℕ) : SetIdeal ℕ where
  Small p := {n | ¬ InIdeal A (Y n ∩ {k | p k})}.Finite
  empty_small := finite_empty.subset fun n hn => hn (inIdeal_of_finite A (by simp))
  subset_small hs h := hs.subset (fun _ hi e => hi
    (e.mono (inter_subset_inter Subset.rfl (fun x hx => h x hx))))
  union_small := by
    intro s t hs ht
    apply (hs.union ht).subset
    intro n hn
    apply or_iff_not_imp_left.mpr
    intro h h'
    have hn₁ : InIdeal A (Y n ∩ {k | s k}) := not_not.mp h
    apply hn
    change InIdeal A (Y n ∩ ({k | s k} ∪ {k | t k}))
    rw [inter_union_distrib_left]
    exact hn₁.union h'

/-- A single set orthogonal to A meets infinitely many prescribed
positive rows infinitely often. -/
theorem hits (h : PairSeparators A) (Y : ℕ → Set ℕ) (hy : ∀ n, ¬ InIdeal A (Y n)) :
    ∃ b, b ∈ Orthogonal A ∧ {n | (Y n ∩ b).Infinite}.Infinite := by
  classical
  have hs : SetIdeal.Positive (rowIdeal A Y) Set.univ := by
    intro hf
    apply infinite_univ (α := ℕ)
    exact hf.subset fun n _ e => hy n (e.mono (fun _ hx => ⟨hx,trivial⟩))
  have hj (a) (ha : a ∈ A) : (rowIdeal A Y).Small (· ∈ a) :=
    finite_empty.subset fun _ hn => hn ((inIdeal_of_mem ha).mono inter_subset_right)
  obtain ⟨T,hm,_,hp,ha⟩ := h.descending hj hs
  have pick (i : ℕ) : ∃ n > i, ∃ b, b ⊆ Y n ∩ T i ∧ b.Infinite ∧ b ∈ Orthogonal A := by
    obtain ⟨n,hn,lt⟩ := (show {n | ¬ InIdeal A (Y n ∩ T i)}.Infinite from hp i).exists_notMem_finite
      (finite_le_nat i)
    exact ⟨n,lt_of_not_ge lt,h.thin hn⟩
  choose n hn b hsub hi ho using pick
  refine ⟨⋃ i, b i,?_,?_⟩
  · intro a hmem
    obtain ⟨k,hf⟩ := ha _ hmem
    apply (((finite_lt_nat k).biUnion fun i _ => ho i _ hmem).union hf).subset
    rintro m ⟨hu,hma⟩
    obtain ⟨i,hmi⟩ := mem_iUnion.mp hu
    rcases lt_or_ge i k with l|l
    · exact Or.inl (mem_iUnion₂.mpr ⟨i,l,hmi,hma⟩)
    exact Or.inr ⟨hm l (hsub i hmi).2,hma⟩
  · intro hf
    obtain ⟨k,hk⟩ := hf.bddAbove
    apply (hn k).not_ge
    exact hk (show (Y (n k) ∩ ⋃ i, b i).Infinite from (hi k).mono (fun _ hm =>
      ⟨(hsub k hm).1,mem_iUnion.mpr ⟨k,hm⟩⟩))

end PairSeparators
end InfinitaryCombinatorics.MADTheory
