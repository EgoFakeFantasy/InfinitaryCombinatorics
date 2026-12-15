import InfinitaryCombinatorics.Forcing.MadBounding
import InfinitaryCombinatorics.MAD.BranchFans

/-!
# The two escaping cases in Guzmán's bounding-forcing argument

See *There is a ⁺-Ramsey MAD family*, Lemma 35 and Proposition 36.
Instead of a syntactic class of trees, require each old set to contain
every ray that it meets infinitely. This invariant suffices for failure
of ⁺-Ramsey once the family is maximal and contains the positive fans.
-/
namespace InfinitaryCombinatorics.Forcing.MadBounding
open Set MADTheory MADTheory.BranchFans MadMiller

variable {B : Type} [CompleteBooleanAlgebra B] {p : B} {v : ℕ → B} {A : Set (Set ℕ)}
  {s t : List ℕ} {a : Set ℕ}

/-- Infinite recurrence on a ray entails containment of the entire ray. -/
def Absorbs (a : Set ℕ) : Prop :=
  ∀ x, (a ∩ ray x).Infinite → ray x ⊆ a

theorem Absorbs.off (h : a ∈ Orthogonal branches) : Absorbs a :=
  fun x hi => False.elim (hi (h _ ⟨x,rfl⟩))

theorem address {x : ℕ → ℕ} {j : ℕ} (hj : j ∈ ray x)
    (h : s <:+ enc.symm j) : s = path x s.length := by
  obtain ⟨m,rfl⟩ := hj
  rw [Equiv.symm_apply_apply] at h
  have l : s.length ≤ m := by simpa only [path_length] using h.length_le
  have e := path_length x s.length
  rcases List.suffix_or_suffix_of_suffix h (path_mono x l) with h' | h'
  · exact h'.eq_of_length e.symm
  exact (h'.eq_of_length e).symm

def near (a : Set ℕ) (n : ℕ) : Set ℕ :=
  {j | ∃ t : List ℕ, enc t ∈ a ∧ n ≤ t.length ∧ t <:+ enc.symm j}

def spread (s : List ℕ) (n : ℕ) : Set ℕ :=
  {j | ∃ k ≥ n, k :: s <:+ enc.symm j}

/-- Every actual ray has just one successor at the given height. -/
theorem miss_spread (s : List ℕ) (x : ℕ → ℕ) :
    ∃ k, ∀ n ≥ k, Disjoint (ray x) (spread s n) := by
  refine ⟨x s.length + 1,fun n hn => disjoint_left.mpr ?_⟩
  rintro j hj ⟨k,hk,e⟩
  have l : k = x s.length := (List.cons.inj
    (show k :: s = x s.length :: path x s.length from address hj e)).1
  exact (hn.trans hk).not_gt (Nat.lt_succ_of_le l.le)

theorem miss_near (x : ℕ → ℕ) (h : (a ∩ ray x).Finite) :
    ∃ k, ∀ n ≥ k, Disjoint (ray x) (near a n) := by
  obtain ⟨k,hk⟩ := (h.image fun i => (enc.symm i).length).bddAbove
  refine ⟨k+1,fun n hn => disjoint_left.mpr ?_⟩
  rintro j hj ⟨t,ht,lt,e⟩
  have m : enc t ∈ ray x := ⟨_,congrArg enc (address hj e).symm⟩
  have le : (enc.symm (enc t)).length ≤ k :=
    hk (mem_image_of_mem _ (show enc t ∈ a ∩ ray x from ⟨ht,m⟩))
  rw [Equiv.symm_apply_apply] at le
  exact (Nat.not_succ_le_self k) ((hn.trans lt).trans le)

/-- Boolean value for arbitrarily many hits in the cone at t. -/
noncomputable def live (v : ℕ → B) (t : List ℕ) :=
  meetValue v (BranchFans.cone t)

theorem live_mono (h : s <:+ t) : live v t ≤ live v s :=
  meetValue_mono (fun _ hj => h.trans hj)

theorem live_root (v : ℕ → B) : live v [] = infiniteValue v := by
  have c : BranchFans.cone [] = univ := eq_univ_of_forall fun _ => List.nil_suffix
  have u : checkSubset B univ = ⊤ := by funext i; simp [checkSubset]
  rw [live,c,meetValue,u,inf_top_eq]

/-- A terminal live cone forces arbitrarily late immediate directions
to occur, with an infinite hit in the union of their cones. -/
theorem terminal (h : p ≤ live v s)
    (stop : ∀ k, p ⊓ live v (k :: s) = ⊥) (n : ℕ) :
    p ≤ meetValue v (spread s n) := by
  induction n with
  | zero =>
    have sub : BranchFans.cone s ⊆ {enc s} ∪ spread s 0 := by
      intro j hj
      by_cases e : s = enc.symm j
      · exact Or.inl (show j = enc s from by rw [e,Equiv.apply_symm_apply])
      have step {t : List ℕ} (l : s <:+ t) (ne : s ≠ t) : ∃ k, k :: s <:+ t := by
        obtain ⟨a,rfl⟩ := l
        induction a using List.reverseRecOn with
        | nil => exact False.elim (ne rfl)
        | append_singleton a i _ => exact ⟨i,a,by simp⟩
      obtain ⟨k,hk⟩ := step hj e
      exact Or.inr ⟨k,Nat.zero_le _,hk⟩
    have a := h.trans (meetValue_mono (v := v) sub)
    rwa [meetValue_union,meetValue_finite (finite_singleton _),bot_sup_eq] at a
  | succ n ih =>
    have d : p ≤ finiteOn v (BranchFans.cone (n :: s)) :=
      (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr (stop n))).trans_eq
        (finiteOn_eq v _).symm
    refine (drop ih d).trans (meetValue_mono ?_)
    rintro _ ⟨⟨m,hm,hk⟩,miss⟩
    exact ⟨m,lt_of_le_of_ne hm (by rintro rfl; exact miss hk),hk⟩

/-- If the name approaches arbitrarily long nodes of a fixed old set,
a captured set may be made orthogonal to *every* ground ray. -/
theorem capture_near (hb : OmegaBounding B) (hp : p ≠ ⊥) (hc : A.Countable)
    (ha : a ∈ A) (ha' : Absorbs a) (miss : ∀ b ∈ A, p ≤ finiteOn v b)
    (h : ∀ n, p ≤ meetValue v (near a n)) :
    ∃ z ∈ Orthogonal A, z ∈ Orthogonal branches ∧ p ⊓ meetValue v z ≠ ⊥ := by
  obtain ⟨q,l,nz,z,ho,hit,avoid⟩ := capture hb hp hc ⟨_,ha⟩ miss _ h
  refine ⟨z,ho,?_,fun e => nz (bot_unique ((le_inf l hit).trans_eq e))⟩
  rintro _ ⟨x,rfl⟩
  by_cases fin : (a ∩ ray x).Finite
  · exact avoid _ (miss_near _ fin)
  exact (ho _ ha).subset (inter_subset_inter_right _ (ha' x fin))

end InfinitaryCombinatorics.Forcing.MadBounding
