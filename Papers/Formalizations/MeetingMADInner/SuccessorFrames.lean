import Formalizations.MeetingMADInner.SuccessorFrameGeometry
import Formalizations.MeetingMAD.GlobalCalendarRecursion

/-! # The actual successor-cardinal ReaderLocalFrame

Both predecessor-cofinality branches instantiate the very same global
calendar interface. In the singular branch, coherent tags use the
parent's subrole 0 and the graded completed sections use subroles n+1.
The child recursion is delegated strictly smaller physical planks. -/
namespace Formalizations.MeetingMADInner
open Set Cardinal Ordinal
open InfinitaryCombinatorics InfinitaryCombinatorics.MADTheory
open InfinitaryCombinatorics.MADTheory.ShelahPlate
open InfinitaryCombinatorics.Invariants InfinitaryCombinatorics.PCF
open InfinitaryCombinatorics.DoddJensen
open Formalizations.MeetingMAD

noncomputable def BlockReaderData.toChunk {B A : Set SIndex}
    (D : BlockReaderData B A) : ReaderChunk where
  coords := B
  slots := A
  contained := D.contained
  Rows := D.Rows
  read := D.read
  inside := D.inside
  cover := D.cover
  anchor := D.anchor
  readBound := D.readBound
  slotCard := D.slotCard
  rowCard := D.rowCard
  anchorSmall := D.anchorSmall

private theorem empty_chunkable {K : Type} (C : K → ReaderChunk) :
    ReaderChunk.Chunkable C (∅ : Set SIndex) := by
  apply ReaderChunk.chunkable_small
  have hz : #(∅ : Set SIndex) = 0 := by simp
  rw [hz]
  exact lt_min (aleph0_pos.trans aleph0_lt_boundingNumber)
    (aleph0_pos.trans aleph0_lt_splittingNumber)

private theorem slab_disjoint {Y : Set SIndex} {κ : Cardinal.{0}} (P : Planks Y κ)
    {j k : P.roots} (h : j ≠ k) : Disjoint (P.slab j.val) (P.slab k.val) := by
  rw [Set.disjoint_left]
  exact fun _ hj hk => h (Subtype.ext (P.unique j.property k.property hj hk))

private theorem readerRole_subrole_ne {d n m : ℕ} (h : n ≠ m) :
    readerRole d n ≠ readerRole d m := by
  intro e
  have eq : Nat.pair d n = Nat.pair d m := Nat.add_left_cancel e
  exact h (congrArg Prod.snd (Nat.pairEquiv.injective
    (show Nat.pairEquiv (d,n) = Nat.pairEquiv (d,m) from eq)))

/-- The uncountable-cofinality predecessor source, including regular
predecessors and singular predecessors of uncountable cofinality. -/
theorem successorFrame_uncountable_cof (no : ¬ HasInnerMeasurable.{0})
    (R : RoleChannels) (Y : Set SIndex) {κ : Cardinal.{0}} (depth : ℕ)
    (hY : TimeConvex Y) (ord : InitialOrder Y (Order.succ κ))
    (hb : boundingNumber ≤ κ) (hc : ℵ₀ < κ.ord.cof) :
    Nonempty (ReaderLocalFrame R Y (Order.succ κ) depth) := by
  classical
  have hk := aleph0_lt_boundingNumber.le.trans hb
  obtain ⟨P⟩ := planks_exist hk ord
  obtain ⟨I⟩ := rootIndex_exists P ord hk
  let A (j : P.roots) := P.slab j.val ∩ R.channel (readerRole depth 0)
  have hAc (j : P.roots) : #(A j) = κ :=
    R.localized _ (slab_convex P hY j) (P.full _ j.property) hb
  let data (j : P.roots) := Classical.choice
    (relativeBlockReader_of_noInnerMeasurable no P ord hb hc j inter_subset_left (hAc j))
  let C (j : P.roots) : ReaderChunk := (data j).toChunk
  have identity (j : P.roots) : (C j).coords = RelativeBlockPrefix P j := rfl
  have prev (β : LocalIndex κ) : ReaderChunk.Chunkable C (Y ∩ Iio (I.point β).val) := by
    by_cases ne : (Iio β).Nonempty
    · by_cases hb' : ℵ₀ < Order.cof (Iio β)
      · apply ReaderChunk.chunkable_covered
        intro Z hZ hsub
        obtain ⟨x,hx,hZx⟩ := relativePrefix_reuse_at_uncountable_root P I β hb' Z hZ hsub
        exact ⟨I.point x,hZx,completedPrefix_before P I hx⟩
      · obtain ⟨x,hx⟩ := countable_root_prefix_union P I β ne (le_of_not_gt hb')
        rw [hx]
        exact ReaderChunk.chunkable_iUnion (fun n => RelativeBlockPrefix P (I.point (x n).val))
          (fun n => ReaderChunk.chunkable_covered (ReaderChunk.covered_self C (I.point (x n).val)))
    · rw [noEarlierPrefix_at_empty_index P I β ne]
      exact empty_chunkable C
  refine ⟨{ K := P.roots
            C := C
            inside := fun j => relativePrefix_inside P j
            subRole := fun _ => 0
            inRole := fun _ => inter_subset_right
            disjoint := fun j k e => (slab_disjoint P e).mono inter_subset_left inter_subset_left
            J := P.roots
            child := fun j => P.slab j.val
            childSub := fun j => P.sub _ j.property
            childSize := fun j => (P.full _ j.property).1.trans_lt (Order.lt_succ κ)
            childInitial := fun j => by rw [(P.full _ j.property).1]; exact P.full _ j.property
            childConvex := fun j => slab_convex P hY j
            childDisjoint := fun j k e => slab_disjoint P e
            childCover := fun i hi => by obtain ⟨j,hj,hij⟩ := P.cover i hi; exact ⟨⟨j,hj⟩,hij⟩
            rootPrefix := ?_ }⟩
  intro j i hi
  rw [earlier_part_eq P j hi]
  obtain ⟨β,rfl⟩ := I.onto j
  exact prev β

/-- The countable-cofinality singular predecessor source, using all
actual coherent weak-square reader tags and the graded completed blocks. -/
theorem successorFrame_countable_cof (no : ¬ HasInnerMeasurable.{0})
    (R : RoleChannels) (Y : Set SIndex) {κ : Cardinal.{0}} (depth : ℕ)
    (hY : TimeConvex Y) (ord : InitialOrder Y (Order.succ κ))
    (hb : boundingNumber ≤ κ) (hκ : κ.IsSingular) (hc : κ.ord.cof = ℵ₀) :
    Nonempty (ReaderLocalFrame R Y (Order.succ κ) depth) := by
  classical
  have hk := aleph0_lt_boundingNumber.le.trans hb
  obtain ⟨P⟩ := planks_exist hk ord
  obtain ⟨I⟩ := rootIndex_exists P ord hk
  obtain ⟨L⟩ := readerLevels_exists hκ hc hb
  obtain ⟨W⟩ := indexSquare_of_noInnerMeasurable no hκ
  obtain ⟨G⟩ := gradedSeeds_exists ord I L
  let A (x : LocalIndex κ) := P.slab (I.point x).val ∩ R.channel (readerRole depth 0)
  have hA (x : LocalIndex κ) : A x ⊆ P.slab (I.point x).val ∧ #(A x) = κ :=
    ⟨inter_subset_left,R.localized _ (slab_convex P hY (I.point x)) (P.full _ (I.point x).property) hb⟩
  obtain ⟨B⟩ := squareChartBook_exists I L W G hk A hA
  let Q (x : LocalIndex κ) (n : ℕ) := InitialCut (P.slab (I.point x).val) (L.val n)
  let SA (x : LocalIndex κ) (n : ℕ) := Q x n ∩ R.channel (readerRole depth (n+1))
  have hSA (x : LocalIndex κ) (n : ℕ) : #(SA x n) = L.val n := by
    exact R.localized _ (initialCut_convex (slab_convex P hY (I.point x)) (L.val n))
      (initialCut_order ((L.below n).le.trans_eq (P.full _ (I.point x).property).1.symm)) (L.large n)
  let tagData (t : SquareTag W L.val) := Classical.choice (chartReader_of_noInnerMeasurable B.system no t)
  let completedData (x : LocalIndex κ) (n : ℕ) := Classical.choice
    (singularCompletedReader I L G no x n inter_subset_left (hSA x n))
  let K := SquareTag W L.val ⊕ (LocalIndex κ × ℕ)
  let C : K → ReaderChunk
    | .inl t => (tagData t).toChunk
    | .inr p => (completedData p.1 p.2).toChunk
  let subRole : K → ℕ
    | .inl _ => 0
    | .inr p => p.2 + 1
  have inRole (k : K) : (C k).slots ⊆ R.channel (readerRole depth (subRole k)) := by
    cases k with
    | inl t => exact (B.slotSource t).trans inter_subset_right
    | inr p => exact inter_subset_right
  have inside (k : K) : (C k).coords ⊆ Y := by
    cases k with
    | inl t => exact chartCoords_in_local B (fun x => (hA x).1) t
    | inr p =>
      exact (show singularCompletedCoords I L G p.1 p.2 ⊆ RelativeBlockPrefix P (I.point p.1) from
        (subset_iUnion (singularCompletedCoords I L G p.1) p.2).trans_eq (singularCompletedCoords_union I L G p.1)).trans
        (relativePrefix_inside P (I.point p.1))
  have disj (k l : K) (ne : k ≠ l) : Disjoint (C k).slots (C l).slots := by
    rcases k with t | ⟨x,n⟩
    · rcases l with q | ⟨y,m⟩
      · exact B.system.distinct t q (fun e => ne (congrArg Sum.inl e))
      · exact (R.disjoint _ _ (readerRole_subrole_ne (Nat.zero_ne_add_one m))).mono
          (inRole (.inl t)) (inRole (.inr (y,m)))
    · rcases l with q | ⟨y,m⟩
      · exact (R.disjoint _ _ (readerRole_subrole_ne (Nat.succ_ne_zero n))).mono
          (inRole (.inr (x,n))) (inRole (.inl q))
      · by_cases e : n = m
        · subst m
          have neq : I.point x ≠ I.point y := fun he => ne (congrArg Sum.inr (Prod.ext (I.mono.injective he) rfl))
          exact (slab_disjoint P neq).mono (inter_subset_left.trans (initialCut_subset _ _))
            (inter_subset_left.trans (initialCut_subset _ _))
        · exact (R.disjoint _ _ (readerRole_subrole_ne (fun h => e (Nat.add_right_cancel h)))).mono
            (inRole (.inr (x,n))) (inRole (.inr (y,m)))
  have completed (x : LocalIndex κ) : ReaderChunk.Chunkable C (RelativeBlockPrefix P (I.point x)) := by
    rw [← singularCompletedCoords_union I L G x]
    exact ReaderChunk.chunkable_iUnion (singularCompletedCoords I L G x)
      (fun n => ReaderChunk.chunkable_covered (ReaderChunk.covered_self C (.inr (x,n))))
  have prev (β : LocalIndex κ) : ReaderChunk.Chunkable C (Y ∩ Iio (I.point β).val) := by
    by_cases ne : (Iio β).Nonempty
    · by_cases hcβ : ℵ₀ < Order.cof (Iio β)
      · obtain ⟨D,hD,hcov,hgood⟩ := singular_limit_prefix B (fun x => (hA x).1) hc β hcβ
        refine ⟨D,hD,fun z hz => hcov z hz.1 hz.2,?_⟩
        intro n
        rcases hgood n with e | h
        · apply Or.inr
          have hz : #(∅ : Set SIndex) = 0 := by simp
          rw [e,hz]
          exact lt_min (aleph0_pos.trans aleph0_lt_boundingNumber) (aleph0_pos.trans aleph0_lt_splittingNumber)
        · exact Or.inl (fun Z hZ hsub => by obtain ⟨q,hq,hd⟩ := h Z hZ hsub; exact ⟨.inl q,hq,hd⟩)
      · obtain ⟨x,hx⟩ := countable_root_prefix_union P I β ne (le_of_not_gt hcβ)
        rw [hx]
        exact ReaderChunk.chunkable_iUnion (fun n => RelativeBlockPrefix P (I.point (x n).val))
          (fun n => completed (x n).val)
    · rw [noEarlierPrefix_at_empty_index P I β ne]
      exact empty_chunkable C
  refine ⟨{ K := K
            C := C
            inside := inside
            subRole := subRole
            inRole := inRole
            disjoint := disj
            J := P.roots
            child := fun j => P.slab j.val
            childSub := fun j => P.sub _ j.property
            childSize := fun j => (P.full _ j.property).1.trans_lt (Order.lt_succ κ)
            childInitial := fun j => by rw [(P.full _ j.property).1]; exact P.full _ j.property
            childConvex := fun j => slab_convex P hY j
            childDisjoint := fun j k e => slab_disjoint P e
            childCover := fun i hi => by obtain ⟨j,hj,hij⟩ := P.cover i hi; exact ⟨⟨j,hj⟩,hij⟩
            rootPrefix := ?_ }⟩
  intro j i hi
  rw [earlier_part_eq P j hi]
  obtain ⟨β,rfl⟩ := I.onto j
  exact prev β

/-- All successor levels of the exact global recursion under no inner
measurable. The successor predecessor κ is at least b. -/
theorem successorFrame_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{0})
    (R : RoleChannels) (Y : Set SIndex) {κ : Cardinal.{0}} (depth : ℕ)
    (hY : TimeConvex Y) (ord : InitialOrder Y (Order.succ κ))
    (hb : boundingNumber ≤ κ) : Nonempty (ReaderLocalFrame R Y (Order.succ κ) depth) := by
  by_cases hc : ℵ₀ < κ.ord.cof
  · exact successorFrame_uncountable_cof no R Y depth hY ord hb hc
  · have inf := aleph0_lt_boundingNumber.trans_le hb
    have co : κ.ord.cof = ℵ₀ := le_antisymm (le_of_not_gt hc)
      ((isRegular_cof (isSuccLimit_ord inf.le)).aleph0_le)
    have sing : κ.IsSingular := ⟨inf.le,(co.trans_lt inf).ne⟩
    exact successorFrame_countable_cof no R Y depth hY ord hb sing co

end Formalizations.MeetingMADInner

#print axioms Formalizations.MeetingMADInner.successorFrame_uncountable_cof
#print axioms Formalizations.MeetingMADInner.successorFrame_countable_cof
#print axioms Formalizations.MeetingMADInner.successorFrame_of_noInnerMeasurable