import InfinitaryCombinatorics.Forcing.MadMillerTrace

/-!
# Finite samples along a finitely branching tree

A trace-small set for the Miller trace. The samples are attached to
*every* immediate successor of a tree node, even successors outside the
tree. Each sample is finite. A path visiting infinitely many samples
must stay on the original finitely branching tree.

This is the tree argument of Chodounský–Guzmán, *Indestructibility of
ideals and MAD families*, APAL 172 (2021), 102905, Proposition 12 and
Corollary 13 (Hrušák–Zapletal), specialized to the Kσ trace. Initial
segments follow the reversed convention of MadMiller.path.
-/
namespace InfinitaryCombinatorics.Forcing.MadMiller
open Set Invariants

/-- All consecutive choices along s satisfy the local branching bounds. -/
def boundedNodes (b : List ℕ → ℕ) : Set (List ℕ) :=
  {s | ∀ i t, i :: t <:+ s → i ≤ b t}

theorem node_suffix {b : List ℕ → ℕ} {s t : List ℕ}
    (ht : t ∈ boundedNodes b) (h : s <:+ t) : s ∈ boundedNodes b :=
  fun _ _ h' => ht _ _ (h'.trans h)

theorem finite_layer (b : List ℕ → ℕ) (n : ℕ) :
    {s ∈ boundedNodes b | s.length = n}.Finite := by
  induction n with
  | zero =>
    apply (finite_singleton ([] : List ℕ)).subset
    intro s hs
    exact List.length_eq_zero_iff.mp hs.2
  | succ n ih =>
    apply (ih.biUnion fun t _ => (finite_le_nat (b t)).image (fun i => i :: t)).subset
    rintro s ⟨hs,h⟩
    cases s with
    | nil => exact False.elim (Nat.succ_ne_zero _ h.symm)
    | cons i t =>
      have mem : t ∈ boundedNodes b := node_suffix hs (List.suffix_cons _ _)
      exact mem_iUnion₂.mpr ⟨t,⟨mem,Nat.succ.inj h⟩,i,hs _ _ (List.suffix_refl _),rfl⟩

private theorem tree_bound (b : List ℕ → ℕ) :
    ∃ g : ℕ → ℕ, ∀ x : ℕ → ℕ, (∀ n, path x n ∈ boundedNodes b) → EventuallyLE x g := by
  choose g hg using fun n => ((finite_layer b n).image b).bddAbove
  refine ⟨g,fun x hx => ⟨0,fun n _ => ?_⟩⟩
  exact (hx (n+1) (x n) (path x n) (List.suffix_refl _)).trans
    (hg n (mem_image_of_mem b ⟨hx n,path_length x n⟩))

theorem boundedNodes_small (b : List ℕ → ℕ) : trace.Small (· ∈ boundedNodes b) := by
  obtain ⟨g,hg⟩ := tree_bound b
  refine ⟨g,fun x hx => hg x fun n => ?_⟩
  obtain ⟨m,le,hm⟩ := hx n
  exact node_suffix hm (path_mono x le)

/-- Samples include off-tree successors, not merely the finitely many
successors allowed by the branching bound. -/
def childSamples (b : List ℕ → ℕ) (K : List ℕ → Set (List ℕ)) : Set (List ℕ) :=
  {s | ∃ t ∈ boundedNodes b, ∃ i : ℕ, i :: t <:+ s ∧ s ∈ K (i :: t)}

theorem childSamples_small (b : List ℕ → ℕ) {K : List ℕ → Set (List ℕ)}
    (fin : ∀ s, (K s).Finite) : trace.Small (· ∈ childSamples b K) := by
  obtain ⟨g,hg⟩ := tree_bound b
  refine ⟨g,fun x hx => hg x fun n => ?_⟩
  obtain ⟨k,hk⟩ := (((finite_le_nat n).biUnion (fun j _ => fin (path x j))).image
    List.length).bddAbove
  obtain ⟨m,ge,t,ht,i,hit,hm⟩ := hx (k+1)
  rcases le_or_gt n t.length with le | lt
  · have sub : t <:+ path x m := (List.suffix_cons _ _).trans hit
    have nm := le.trans (sub.length_le.trans_eq (path_length x m))
    rcases List.suffix_or_suffix_of_suffix (path_mono x nm) sub with l | r
    · exact node_suffix ht l
    have e := r.eq_of_length (le.antisymm (r.length_le.trans_eq (path_length x n))
      |>.symm.trans (path_length x n).symm)
    exact e ▸ ht
  have im := hit.length_le.trans_eq (path_length x m)
  have eq : path x (i :: t).length = i :: t := by
    rcases List.suffix_or_suffix_of_suffix (path_mono x im) hit with l | r
    · exact l.eq_of_length (path_length _ _)
    exact (r.eq_of_length (path_length _ _).symm).symm
  have low : (path x m).length ≤ k :=
    hk (mem_image_of_mem _ (mem_iUnion₂.mpr ⟨(i :: t).length,lt,by rw [eq]; exact hm⟩))
  exact False.elim (Nat.not_succ_le_self _ (ge.trans ((path_length x m).symm.le.trans low)))

end InfinitaryCombinatorics.Forcing.MadMiller
