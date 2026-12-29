import InfinitaryCombinatorics.MAD.CantorFinBW
import InfinitaryCombinatorics.MAD.Happy
import Mathlib.Order.Zorn
import Mathlib.Topology.Bases

/-!
# Removing relatively open pieces on positive restrictions

Record an open set of deleted parameters and a positive set of indices.
A strict increase of the open set allows thinning the indices modulo
finite error. Second countability gives a countable cofinal sample of
any such chain, so positive pseudointersections suffice at its limit.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal TopologicalSpace

variable {L : SetIdeal ℕ} {Y : Set ℕ}

namespace PositiveOpenKernel

/-- The running intersections are positive because each almost contains
one member of the chain. Intersect the pseudointersection with the
original domain to recover literal containment. -/
private theorem fuse (hl : Admissible L) (hp : PositivePseudointersections L)
    (hy : Positive L Y) {I : Type*} (S : I → Set ℕ)
    (sub : ∀ i, S i ⊆ Y) (pos : ∀ i, Positive L (S i))
    (cmp : ∀ i j, AlmostSubset (S i) (S j) ∨ AlmostSubset (S j) (S i))
    {D : Set I} (hd : D.Countable) :
    ∃ Z ⊆ Y, Positive L Z ∧ ∀ i ∈ D, AlmostSubset Z (S i) := by
  rcases D.eq_empty_or_nonempty with rfl | ne
  · exact ⟨Y,Subset.rfl,hy,fun _ h => h.elim⟩
  obtain ⟨f,rfl⟩ := hd.exists_eq_range ne
  let A : ℕ → Set ℕ := Nat.rec (motive := fun _ => Set ℕ) Y (fun n t => t ∩ S (f n))
  have dec : Antitone A := antitone_nat_of_succ_le fun _ => inter_subset_left
  have lower (n : ℕ) : ∃ i, AlmostSubset (S i) (A n) := by
    induction n with
    | zero => exact ⟨f 0,almostSubset_of_subset (sub _)⟩
    | succ n ih =>
      obtain ⟨i,hi⟩ := ih
      rcases cmp i (f n) with h | h
      · exact ⟨i,hi.inter h⟩
      exact ⟨f n,(h.trans hi).inter (.refl _)⟩
  have live (n : ℕ) : Positive L (A n) := by
    obtain ⟨i,hi⟩ := lower n
    exact (pos i).mono_almost hl hi
  obtain ⟨R,hr,bound⟩ := hp A dec live
  have h : AlmostSubset R Y := bound 0
  refine ⟨R ∩ Y,inter_subset_right,hr.mono_almost hl ((AlmostSubset.refl R).inter h),?_⟩
  rintro _ ⟨n,rfl⟩
  have step : A (n+1) ⊆ S (f n) := inter_subset_right
  exact (almostSubset_of_subset inter_subset_left).trans
    ((bound (n+1)).trans (almostSubset_of_subset step))

variable {X : Type*} [TopologicalSpace X]

/-- For a chain of open sets this is a countable cofinal subfamily.
A greatest member, if present, must be retained explicitly. -/
private theorem sample [SecondCountableTopology X] {I : Type*} (O : I → Set X)
    (ho : ∀ i, IsOpen (O i)) :
    ∃ D : Set I, D.Countable ∧ ∀ i, ∃ j ∈ D, ¬ O j ⊂ O i := by
  by_cases top : ∃ i, ∀ j, O j ⊆ O i
  · obtain ⟨i,hi⟩ := top
    exact ⟨{i},countable_singleton i,fun j => ⟨i,mem_singleton _,fun h => h.2 (hi j)⟩⟩
  obtain ⟨D,hd,eq⟩ := eq_open_union_countable O ho
  refine ⟨D,hd,fun i => ?_⟩
  by_contra miss
  apply top
  refine ⟨i,fun j x hx => ?_⟩
  have mem : x ∈ ⋃ t ∈ D, O t := by
    rw [eq]
    exact mem_iUnion.mpr ⟨j,hx⟩
  obtain ⟨t,ht,hxt⟩ := mem_iUnion₂.mp mem
  have lt : O t ⊂ O i := Classical.byContradiction fun h => miss ⟨t,ht,h⟩
  exact lt.1 hxt

private structure Stage (L : SetIdeal ℕ) (Y : Set ℕ) (bad : Set X → Set ℕ → Prop) where
  area : Set X
  indices : Set ℕ
  op : IsOpen area
  sub : indices ⊆ Y
  pos : Positive L indices
  deleted : ∀ x ∈ area, bad {x} indices

end PositiveOpenKernel

open PositiveOpenKernel

/-- Outside a closed kernel each singleton passes the given test. Inside,
no nonempty relatively open set passes it on any positive refinement. -/
theorem exists_positive_open_kernel {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] (hl : Admissible L) (hp : PositivePseudointersections L)
    (bad : Set X → Set ℕ → Prop)
    (hdom : ∀ {U : Set X} {H Z : Set ℕ}, AlmostSubset H Z → bad U Z → bad U H)
    (hpar : ∀ {U V : Set X} {Z : Set ℕ}, V ⊆ U → bad U Z → bad V Z)
    (hy : Positive L Y) :
    ∃ Z ⊆ Y, Positive L Z ∧ ∃ F : Set X, IsClosed F ∧
      (∀ x ∉ F, bad {x} Z) ∧
      ∀ U : Set X, IsOpen U → (F ∩ U).Nonempty →
        ∀ W ⊆ Z, Positive L W → ¬ bad (F ∩ U) W := by
  let R (a b : Stage L Y bad) := a.area ⊂ b.area ∧ AlmostSubset b.indices a.indices
  let C := maxChain R
  have maximal : @IsMaxChain _ R C := maxChain_spec
  let O (i : C) := i.val.area
  let S (i : C) := i.val.indices
  have down (i j : C) (h : ¬ O i ⊂ O j) : AlmostSubset (S i) (S j) := by
    by_cases e : i = j
    · subst j
      exact .refl _
    rcases maximal.1 i.property j.property (fun he => e (Subtype.ext he)) with step | step
    · exact (h step.1).elim
    exact step.2
  have cmp (i j : C) : AlmostSubset (S i) (S j) ∨ AlmostSubset (S j) (S i) := by
    by_cases h : O i ⊂ O j
    · exact Or.inr (down j i (fun rev => h.2 rev.1))
    exact Or.inl (down i j h)
  obtain ⟨D,hd,cof⟩ := sample O (fun i => i.val.op)
  obtain ⟨Z,sub,pos,bd⟩ := fuse hl hp hy S (fun i => i.val.sub) (fun i => i.val.pos) cmp hd
  have bound (i : C) : AlmostSubset Z (S i) := by
    obtain ⟨j,hj,h⟩ := cof i
    exact (bd j hj).trans (down j i h)
  let G := ⋃ i, O i
  have op : IsOpen G := isOpen_iUnion fun i => i.val.op
  have out (x : X) (hx : x ∈ G) : bad {x} Z := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact hdom (bound i) (i.val.deleted x hi)
  refine ⟨Z,sub,pos,Gᶜ,op.isClosed_compl,fun x hx => out x (not_not.mp hx),?_⟩
  rintro U hu ⟨x,hx,hxu⟩ W hw pw test
  have deleted (y : X) (hy : y ∈ G ∪ U) : bad {y} W := by
    by_cases hg : y ∈ G
    · exact hdom (almostSubset_of_subset hw) (out y hg)
    have hit : y ∈ Gᶜ ∩ U := ⟨hg,Or.resolve_left hy hg⟩
    exact hpar (singleton_subset_iff.mpr hit) test
  let b : Stage L Y bad := ⟨G ∪ U,W,op.union hu,hw.trans sub,pw,deleted⟩
  have ext (a : Stage L Y bad) (ha : a ∈ C) : R a b := by
    have inside : a.area ⊆ G := subset_iUnion O (⟨a,ha⟩ : C)
    refine ⟨⟨inside.trans subset_union_left,fun back => hx (inside (back (Or.inr hxu)))⟩,?_⟩
    exact (almostSubset_of_subset hw).trans (bound ⟨a,ha⟩)
  have add : IsChain R (insert b C) := maximal.1.insert fun a ha _ => Or.inr (ext a ha)
  have eq : C = insert b C := maximal.2 add (subset_insert _ _)
  have mem : b ∈ C := by rw [eq]; exact mem_insert _ _
  exact (ext b mem).1.2 Subset.rfl

end InfinitaryCombinatorics.MADTheory
