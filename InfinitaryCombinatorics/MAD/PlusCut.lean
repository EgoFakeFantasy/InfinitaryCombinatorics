import InfinitaryCombinatorics.MAD.MillerAvoid

/-!
# Coherent first splits for the ⁺-Ramsey construction

The words already used for positive-set bookkeeping can also describe
the first coordinate which tree-splits a given chart. At a finite stage
of a branch, long compatible words remain uncharged: only earlier
shorter words and the discarded sides enter the avoidance ideal.
-/
namespace InfinitaryCombinatorics.MADTheory.PlusRamsey.Chart
open Set Cardinal Invariants WeakTower

variable {X : SIndex → Set ℕ} {D : Set (Set ℕ)} {M : Set (Batch X)}
  {p q : Chart} {a : Set ℕ} {v : Bool} {w z : Word}

theorem Refines.small (h : Refines q p) (k : Small p a) : Small q a :=
  not_can_iff.mp (fun hc => not_can_iff.mpr k (h.can hc))

theorem side_can (p : Chart) (a : Set ℕ) (v : Bool) (h : p.Small (· ∈ side a (!v))) :
    p.Can (side a v) := by
  by_contra hn
  have b := (not_can_iff.mp hn).union h
  rw [side_flip,union_compl_self] at b
  exact not_can_iff.mpr b ⟨p,p.refl,fun _ _ => mem_univ _⟩

theorem uniform_flip (u : Uniform p (side a v)) : Small p (side a (!v)) := by
  rw [side_flip]
  refine not_can_iff.mp ?_
  rintro ⟨q,hq,h⟩
  exact h [] 0 (hq.uniform u [] 0)

/-- At the first coordinate where both colours can be realized, the bit
is not yet chosen. All preceding bits record a unique large side. -/
structure Cut (X : SIndex → Set ℕ) (p : Chart) (w : Word) : Prop where
  split : ∀ v, Can p (side (X w.stop) v)
  small : ∀ i < w.stop, Small p (side (X i) (!(w.bit i)))

theorem has_cut (hx : TreeSplitting (range X)) (p : Chart) : ∃ w, Cut X p w := by
  classical
  let good (i : SIndex) := ∀ v, p.Can (side (X i) v)
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := hx p
  obtain ⟨j,hj,hn⟩ := wellFounded_lt.has_min {j | good j} ⟨i,hi⟩
  have pick (i : SIndex) : ∃ b : Bool, (j ≤ i → b = false) ∧
      (i < j → p.Small (· ∈ side (X i) (!b))) := by
    rcases lt_or_ge i j with h|h
    · have bad : ¬ good i := fun k => hn i k h
      obtain ⟨v,hv⟩ := not_forall.mp bad
      refine ⟨!v,fun l => (h.not_ge l).elim,fun _ => ?_⟩
      rw [Bool.not_not]
      exact not_can_iff.mp hv
    exact ⟨false,fun _ => rfl,fun e => (e.not_ge h).elim⟩
  choose bits pad small using pick
  exact ⟨⟨j,bits,pad⟩,hj,small⟩

theorem Cut.stop_le (h : Cut X p w) (g : Cut X q z) (l : Refines q p) :
    w.stop ≤ z.stop := by
  by_contra! bad
  exact not_can_iff.mpr (h.small _ bad) (l.can (g.split _))

theorem Cut.compatible (h : Cut X p w) (g : Cut X q z) (l : Refines q p) :
    Compatible w z := by
  intro i hi hj
  by_contra hn
  have e : (!(w.bit i)) = z.bit i := by
    revert hn
    cases w.bit i <;> cases z.bit i <;> simp
  have bad := h.small i hi
  rw [e] at bad
  exact not_can_iff.mpr bad (l.can (side_can _ _ _ (g.small i hj)))

theorem Cut.next_bit (h : Cut X p w) (g : Cut X q z) (l : Refines q p)
    (u : Uniform q (side (X w.stop) v)) : w.stop < z.stop ∧ z.bit w.stop = v := by
  have lt : w.stop < z.stop := by
    refine lt_of_le_of_ne (h.stop_le g l) fun he => ?_
    have bad := uniform_flip u
    rw [he] at bad
    exact not_can_iff.mpr bad (g.split _)
  refine ⟨lt,?_⟩
  by_contra hn
  have e : (!(z.bit w.stop)) = v := by
    revert hn
    cases z.bit w.stop <;> cases v <;> simp
  have bad := g.small _ lt
  rw [e] at bad
  exact not_can_iff.mpr bad ⟨q,q.refl,u⟩

/-- A batch becomes payable as soon as one of its keys is strictly
shorter than the current word and compatible with it. -/
def early (D : Set (Set ℕ)) (M : Set (Batch X)) (w : Word) : Set (Set ℕ) :=
  D ∪ ⋃ p ∈ {p ∈ M | ∃ l ∈ p.keys, Compatible l w ∧ l.stop < w.stop}, p.members

def tests (D : Set (Set ℕ)) (M : Set (Batch X)) (w : Word) : Set (Set ℕ) :=
  early D M w ∪ range (fun i : Iio w.stop => side (X i.val) (!(w.bit i.val)))

theorem tests_mono (h : Compatible w z) (l : w.stop ≤ z.stop) :
    tests D M w ⊆ tests D M z := by
  rintro a ((ha | ha) | ⟨i,rfl⟩)
  · exact Or.inl (Or.inl ha)
  · obtain ⟨u,⟨hu,r,hr,cr,lt⟩,hm⟩ := mem_iUnion₂.mp ha
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨u,⟨hu,r,hr,fun i hi hj =>
      (cr i hi (hi.trans lt)).trans (h i (hi.trans lt) hj),lt.trans_le l⟩,hm⟩))
  right
  refine ⟨⟨i.val,i.property.trans_le l⟩,?_⟩
  exact congrArg (fun b : Bool => side (X i.val) (!b))
    (h _ i.property (i.property.trans_le l)).symm

/-- There is at most one payable batch per earlier coordinate. No regularity
of 𝔰 is needed, since each batch is countable. -/
theorem tests_lt (st : Stage D M) (w : Word) :
    #(tests D M w) < R0.splittingNumber := by
  let B (i : Iio w.stop) := {p ∈ M | ∃ l ∈ p.keys, Compatible l w ∧ l.stop = i.val}
  let C (i : Iio w.stop) :=
    insert (side (X i.val) (!(w.bit i.val))) (⋃ p ∈ B i, p.members)
  have small (i : Iio w.stop) : (C i).Countable := by
    have sub : (B i).Subsingleton := by
      rintro p ⟨hp,l,hl,cl,el⟩ q ⟨hq,r,hr,cr,er⟩
      by_contra hn
      have he := same_at cl cr (el.trans_lt i.property) (el.trans er.symm)
      exact disjoint_left.mp (st.sep hp hq hn) hl (he.symm ▸ hr)
    exact (sub.finite.countable.biUnion (fun p _ => p.count)).insert _
  have sub : tests D M w ⊆ D ∪ ⋃ i, C i := by
    rintro a ((ha | ha) | ⟨i,rfl⟩)
    · exact Or.inl ha
    · obtain ⟨p,⟨hp,l,hl,cl,ht⟩,h⟩ := mem_iUnion₂.mp ha
      exact Or.inr (mem_iUnion.mpr ⟨⟨l.stop,ht⟩,Or.inr
        (mem_iUnion₂.mpr ⟨p,⟨hp,l,hl,cl,rfl⟩,h⟩)⟩)
    exact Or.inr (mem_iUnion.mpr ⟨i,mem_insert _ _⟩)
  have hlt : #(Iio w.stop) < R0.splittingNumber := lt_ord.mp (Ordinal.typein_lt_self _)
  exact (mk_le_mk_of_subset sub).trans_lt ((mk_union_le _ _).trans_lt
    (add_lt_of_lt aleph0_lt_splittingNumber.le
      ((le_aleph0_iff_set_countable.mpr st.seed).trans_lt aleph0_lt_splittingNumber)
      ((union_bound (le_max_left _ _) (le_max_right _ _) C
        (fun i => (le_aleph0_iff_set_countable.mpr (small i)).trans (le_max_left _ _))).trans_lt
          (max_lt aleph0_lt_splittingNumber hlt))))

theorem Cut.small_tests (h : Cut X p w)
    (thin : ∀ a ∈ family D M, Thin p a) :
    ∀ a ∈ tests D M w, Small p a := by
  rintro a ((ha | ha) | ⟨i,rfl⟩)
  · exact (thin _ (Or.inl ha)).small
  · obtain ⟨u,hu,hm⟩ := mem_iUnion₂.mp ha
    exact (thin _ (Or.inr (mem_iUnion₂.mpr ⟨u,hu.1,hm⟩))).small
  exact h.small _ i.property

theorem Cut.child (h : Cut X p w) (st : Stage D M)
    (sd : R0.splittingNumber ≤ dominatingNumber)
    (rise : p.Rising) (thin : ∀ a ∈ family D M, Thin p a) (v : Bool) :
    ∃ q : Chart, q.Refines p ∧ (p.node []).length < (q.node []).length ∧
      Uniform q (side (X w.stop) v) ∧
      ∀ y, q.Through y → ¬ InIdeal (tests D M w) (range y) := by
  obtain ⟨r,lr,hr⟩ := h.split v
  obtain ⟨t,lt,ok⟩ := avoid (lr.rising rise) ((tests_lt st w).trans_le sd)
    (fun a ha => lr.small (h.small_tests thin _ ha))
  let q := t.comp (above [0])
  have lq : Refines q t := ⟨above [0],rfl⟩
  refine ⟨q,(lq.trans lt).trans lr,?_,(lq.trans lt).uniform hr,
    fun y hy => ok y (lq.through hy)⟩
  have step : (t.node []).length < (t.node [0]).length :=
    (Nat.lt_succ_self _).trans_le (t.step [] 0).length_le
  exact (lt.trans lr).root.length_le.trans_lt step

end InfinitaryCombinatorics.MADTheory.PlusRamsey.Chart
