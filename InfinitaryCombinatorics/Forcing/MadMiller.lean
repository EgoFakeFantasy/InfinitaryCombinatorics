import InfinitaryCombinatorics.Forcing.IdealNames
import InfinitaryCombinatorics.Forcing.Completion

/-! Miller trees for the MAD preservation tests. As in Brendle–Yatabe
(2005), Definition 2.1.3, every node has an extension with infinitely
many immediate successors. Lists store newest entries first, so tree
extension is the suffix relation. No pruning of nonsplitting levels or
restriction to increasing sequences is built into the order. -/
namespace InfinitaryCombinatorics.Forcing.MadMiller

open Set

/-- Nonempty rational perfect tree, ordered by subtree inclusion. -/
structure Poset where
  tree : Set (List ℕ)
  root : [] ∈ tree
  down : ∀ {s t}, t ∈ tree → s <:+ t → s ∈ tree
  split : ∀ s ∈ tree, ∃ t ∈ tree, s <:+ t ∧ {i : ℕ | i :: t ∈ tree}.Infinite

instance : PartialOrder Poset :=
  PartialOrder.lift Poset.tree (by rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ e; cases e; rfl)

instance : Nonempty Poset :=
  ⟨⟨univ,mem_univ _,fun {_ _} _ _ => mem_univ _,fun s _ =>
    ⟨s,mem_univ _,List.suffix_refl s,infinite_univ⟩⟩⟩

abbrev Algebra := Completion Poset

variable {p q : Poset} {s t u : List ℕ}

/-- Restriction at an arbitrary node, not necessarily a splitting node. -/
def cut (p : Poset) (s : List ℕ) (hs : s ∈ p.tree) : Poset where
  tree := {t ∈ p.tree | t <:+ s ∨ s <:+ t}
  root := ⟨p.root, Or.inl List.nil_suffix⟩
  down := by
    rintro t r ⟨hr,h⟩ htr
    refine ⟨p.down hr htr, ?_⟩
    exact h.elim (fun h' => .inl (htr.trans h')) (List.suffix_or_suffix_of_suffix htr)
  split := by
    rintro t ⟨ht,h⟩
    obtain ⟨r,hr,rt,rs⟩ : ∃ r ∈ p.tree, t <:+ r ∧ s <:+ r :=
      h.elim (fun l => ⟨s,hs,l,List.suffix_refl _⟩) (fun l => ⟨t,ht,List.suffix_refl _,l⟩)
    obtain ⟨w,hw,rw,hf⟩ := p.split r hr
    exact ⟨w,⟨hw,.inr (rs.trans rw)⟩,rt.trans rw,
      hf.mono fun i hi => ⟨hi,.inr ((rs.trans rw).trans (List.suffix_cons i w))⟩⟩

theorem cut_le (hs : s ∈ p.tree) : cut p s hs ≤ p :=
  show (cut p s hs).tree ⊆ p.tree from fun _ h => h.1

theorem mem_of_le (hp : q ≤ p) (hs : s ∈ q.tree) : s ∈ p.tree :=
  (show q.tree ⊆ p.tree from hp) hs

private theorem common_dir {i j : ℕ} (a : i :: s <:+ t) (b : j :: s <:+ t) :
    i = j := by
  rcases List.suffix_or_suffix_of_suffix a b with l | l
  · exact (List.cons.inj (l.eq_of_length rfl)).1
  exact (List.cons.inj (l.eq_of_length rfl)).1.symm

/-- A stem shared by all branches is in the tree. -/
theorem through_of_comparable (hc : ∀ t ∈ p.tree, t <:+ s ∨ s <:+ t) :
    s ∈ p.tree := by
  obtain ⟨t,_,_,hi⟩ := p.split [] p.root
  obtain ⟨i,hi'⟩ := hi.nonempty
  rcases hc (i :: t) hi' with u | u
  · obtain ⟨j,hj⟩ := hi.exists_notMem_finset {i}
    rcases hc (j :: t) hj.1 with v | v
    · exact False.elim (hj.2 (by simp [common_dir v u]))
    exact p.down hj.1 v
  exact p.down hi' u

/-- The selected successors may be stretched, but must split at the
displayed node, in pairwise different directions. -/
def Separated (f : List ℕ → List ℕ) : Prop :=
  ∀ s, ∃ d : ℕ → ℕ, Function.Injective d ∧ ∀ i, d i :: f s <:+ f (i :: s)

variable {f : List ℕ → List ℕ}

theorem Separated.mono (h : Separated f) (l : s <:+ t) : f s <:+ f t := by
  obtain ⟨a,rfl⟩ := l
  induction a with
  | nil => exact List.suffix_refl _
  | cons i a ih =>
    obtain ⟨d,_,e⟩ := h (a ++ s)
    exact ih.trans ((List.suffix_cons (d i) _).trans (e i))

/-- The downward closure of all selected nodes above a fixed address.
The root argument is an index of the skeleton, not a condition in a
generic filter. -/
def fuse (f : List ℕ → List ℕ) (h : Separated f) (s : List ℕ) : Poset where
  tree := {u | ∃ t, s <:+ t ∧ u <:+ f t}
  root := ⟨s,List.suffix_refl _,List.nil_suffix⟩
  down := by
    rintro u v ⟨t,st,vt⟩ uv
    exact ⟨t,st,uv.trans vt⟩
  split := by
    rintro u ⟨t,st,ut⟩
    obtain ⟨d,hd,e⟩ := h t
    refine ⟨f t,⟨t,st,List.suffix_refl _⟩,ut,(infinite_range_of_injective hd).mono ?_⟩
    rintro _ ⟨i,rfl⟩
    exact ⟨i :: t,st.trans (List.suffix_cons _ _),e i⟩

theorem fuse_le {h : Separated f} (incl : ∀ t, s <:+ t → f t ∈ p.tree) :
    fuse f h s ≤ p := by
  change (fuse f h s).tree ⊆ p.tree
  rintro u ⟨t,st,ut⟩
  exact p.down (incl t st) ut

theorem fuse_child {h : Separated f} (i : ℕ) : fuse f h (i :: s) ≤ fuse f h s :=
  fuse_le fun t it => ⟨t,(List.suffix_cons _ _).trans it,List.suffix_refl _⟩

private theorem child_of_lt (st : s <:+ t) (ne : s ≠ t) :
    ∃ i, i :: s <:+ t := by
  obtain ⟨a,rfl⟩ := st
  induction a using List.reverseRecOn with
  | nil => exact False.elim (ne rfl)
  | append_singleton a i _ => exact ⟨i, a, by simp⟩

/-- Every stronger tree has a further restriction in a selected child.
This is a density statement in the actual tree order, not just a
claim that a certain set is comeagre on the body. -/
theorem child_dense {h : Separated f} (hp : p ≤ fuse f h s) :
    ∃ q ≤ p, ∃ i, q ≤ fuse f h (i :: s) := by
  have through : f s ∈ p.tree := by
    apply through_of_comparable
    intro t ht
    obtain ⟨u,su,tu⟩ := mem_of_le hp ht
    exact List.suffix_or_suffix_of_suffix tu (h.mono su)
  obtain ⟨t,ht,st,hi⟩ := p.split (f s) through
  obtain ⟨n,hn⟩ := hi.nonempty
  have low : (f s).length < (n :: t).length :=
    Nat.lt_succ_of_le st.length_le
  obtain ⟨u,su,tu⟩ := mem_of_le hp hn
  obtain ⟨i,iu⟩ := child_of_lt su (by
    intro e
    subst u
    exact low.not_ge tu.length_le)
  obtain ⟨d,hd,br⟩ := h s
  have it : d i :: f s <:+ n :: t := by
    rcases List.suffix_or_suffix_of_suffix ((br i).trans (h.mono iu)) tu with l | l
    · exact l
    exact (l.eq_of_length (le_antisymm l.length_le low)).symm ▸ List.suffix_refl _
  refine ⟨cut p _ hn, cut_le hn, i, ?_⟩
  change (cut p _ hn).tree ⊆ _
  rintro w ⟨hw,hw'⟩
  rcases hw' with l | l
  · exact ⟨u,iu,l.trans tu⟩
  obtain ⟨v,sv,wv⟩ := mem_of_le hp hw
  obtain ⟨j,jv⟩ := child_of_lt sv (by
    intro e
    subst v
    exact low.not_ge (l.trans wv).length_le)
  have eq := hd (common_dir ((it.trans l).trans wv) ((br j).trans (h.mono jv)))
  exact ⟨v,eq.symm ▸ jv,wv⟩

end InfinitaryCombinatorics.Forcing.MadMiller
