import InfinitaryCombinatorics.MAD.PlateAssembly
import InfinitaryCombinatorics.PCF.TimedSSH

/-!
# Schedules across limit cardinals

A level consists of positions with the same initial-segment cardinality,
rounded up to 𝔟. The prefix through level κ has size at most κ⁺, so
the countable covering formula supplies at most κ⁺⁺ masks there. Place
them inside level κ⁺. Dispersal ensures the test goes beyond that level.
This construction does not use regularity of the ambient cardinal.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants PCF
open scoped Ordinal
variable {Y : Set SIndex} {μ : Cardinal.{0}}

theorem hit_of_countable_formula (h : CountableCoverFormula.{0}) (W : Set SIndex)
    {κ : Cardinal.{0}} (b : boundingNumber ≤ κ) (size : Order.succ #W ≤ κ) :
    Hit W κ := by
  obtain ⟨C,num,shape,cover⟩ := h.cover_subset W
  choose Q few row hit using fun i : C => countable_hit
    (le_aleph0_iff_set_countable.mp (shape _ i.property).2.le)
  refine ⟨⋃ i, Q i,union_bound (aleph0_lt_boundingNumber.le.trans b)
    (num.trans size) Q (fun i => (few i).trans b),?_,?_⟩
  · intro T hT
    obtain ⟨i,hi⟩ := mem_iUnion.mp hT
    exact ⟨(row i T hi).1.trans (shape _ i.property).1,(row i T hi).2⟩
  intro X sub inf
  obtain ⟨f,mono,into⟩ := increasing_sample inf
  obtain ⟨Z,hZ,inc⟩ := cover _ (into.trans sub) ((mk_range_eq f mono.injective).trans mk_nat)
  obtain ⟨T,hT,many⟩ := hit ⟨Z,hZ⟩ _ inc (infinite_range_of_injective mono.injective)
  exact ⟨T,mem_iUnion.mpr ⟨_,hT⟩,many.mono (inter_subset_inter_right _ into)⟩

theorem InitialOrder.parallel_of_limit (ord : InitialOrder Y μ) (b : boundingNumber = ℵ₁)
    (high : boundingNumber < μ) (lim : Order.IsSuccLimit μ) (h : CountableCoverFormula.{0})
    (small : ∀ W : Set SIndex, #W < μ → Parallel W) : Parallel Y := by
  let rank (x : SIndex) := max boundingNumber #(Y ∩ Iio x : Set SIndex)
  have mono : Monotone rank := fun _ _ le => max_le_max le_rfl
    (mk_le_mk_of_subset (inter_subset_inter_right _ (Iio_subset_Iio le)))
  have low (x) : boundingNumber ≤ rank x := le_max_left _ _
  let R := {x ∈ Y | ∀ y ∈ Y, rank y = rank x → x ≤ y}
  have rep (x) (hx : x ∈ Y) : ∃ i : R, rank i.val = rank x := by
    obtain ⟨i,hi,least⟩ := wellFounded_lt.has_min {i ∈ Y | rank i = rank x} ⟨x,hx,rfl⟩
    exact ⟨⟨i,hi.1,fun y hy eq => le_of_not_gt (least y ⟨hy,eq.trans hi.2⟩)⟩,hi.2⟩
  have unique (i j : R) (eq : rank i.val = rank j.val) : i = j :=
    Subtype.ext (le_antisymm (i.property.2 _ j.property.1 eq.symm) (j.property.2 _ i.property.1 eq))
  let W (i : R) := {x ∈ Y | rank x = rank i.val}
  let U (i : R) := {x ∈ Y | rank x ≤ rank i.val}
  let V (i : R) := {x ∈ Y | rank x = Order.succ (rank i.val)}
  have lt (i : R) : rank i.val < μ := max_lt high (ord.2 _ i.property.1)
  have level {κ : Cardinal.{0}} (lo : boundingNumber ≤ κ) (hi : κ < μ) :
      ∃ x ∈ Y, #(Y ∩ Iio x : Set SIndex) = κ ∧ rank x = κ := by
    obtain ⟨x,hx,eq⟩ := ShelahGuessing.first_segment (hi.trans_eq ord.1.symm)
    exact ⟨x,hx,eq,by unfold rank; rw [eq,max_eq_right lo]⟩
  have prefixSize (i : R) : #(U i) ≤ Order.succ (rank i.val) := by
    obtain ⟨x,_,eq,r⟩ := level ((low i.val).trans (Order.le_succ _)) (lim.succ_lt (lt i))
    refine le_trans ?_ eq.le
    apply mk_le_mk_of_subset
    intro y hy
    exact ⟨hy.1,lt_of_not_ge fun le =>
      (Order.lt_succ (rank i.val)).not_ge (r.ge.trans ((mono le).trans hy.2))⟩
  have space (i : R) : Order.succ (Order.succ (rank i.val)) ≤ #(V i) := by
    let θ := Order.succ (Order.succ (rank i.val))
    have below : θ < μ := lim.succ_lt (lim.succ_lt (lt i))
    have long : {x ∈ Y | θ ≤ #(Y ∩ Iio x : Set SIndex)}.Nonempty := by
      obtain ⟨x,hx,eq⟩ := ShelahGuessing.first_segment (below.trans_eq ord.1.symm)
      exact ⟨x,hx,eq.ge⟩
    obtain ⟨x,hx,first⟩ := wellFounded_lt.has_min _ long
    have sub : Y ∩ Iio x ⊆ U i ∪ V i := by
      intro y hy
      rcases le_or_gt (rank y) (rank i.val) with le | gt
      · exact Or.inl ⟨hy.1,le⟩
      have l : rank y ≤ Order.succ (rank i.val) := by
        apply Order.lt_succ_iff.mp
        have pre : #(Y ∩ Iio y : Set SIndex) < Order.succ (Order.succ (rank i.val)) := by
          exact lt_of_not_ge fun h => first y ⟨hy.1,h⟩ hy.2
        exact max_lt ((low i.val).trans_lt ((Order.lt_succ _).trans (Order.lt_succ _))) pre
      exact Or.inr ⟨hy.1,le_antisymm l (Order.succ_le_of_lt gt)⟩
    by_contra! bad
    have inf := aleph0_lt_boundingNumber.le.trans ((low i.val).trans
      ((Order.le_succ _).trans (Order.le_succ _)))
    exact hx.2.not_gt (((mk_le_mk_of_subset sub).trans (mk_union_le _ _)).trans_lt
      (add_lt_of_lt inf ((prefixSize i).trans_lt (Order.lt_succ _)) bad))
  choose Q num row hit using fun i : R => hit_of_countable_formula h (U i)
    ((low i.val).trans ((Order.le_succ _).trans (Order.le_succ _)))
    (Order.succ_le_succ (prefixSize i))
  have embed (i : R) : Nonempty (Q i ↪ V i) := (num i).trans (space i)
  let pos (i : R) := Classical.choice (embed i)
  let seat (p : Σ i, Q i) := (pos p.1 p.2).val
  have atSeat (p : Σ i, Q i) : seat p ∈ V p.1 := (pos p.1 p.2).property
  have inj : Function.Injective seat := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have same := unique i j (Order.succ_injective (((atSeat ⟨i,x⟩).2.symm.trans
      (congrArg rank eq)).trans (atSeat ⟨j,y⟩).2))
    subst j
    have ex : x = y := (pos i).injective (Subtype.ext eq)
    rw [ex]
  have smallW (i : R) : #(W i) < μ := by
    have sub : W i ⊆ U i := fun _ hx => ⟨hx.1,hx.2.le⟩
    exact ((mk_le_mk_of_subset sub).trans (prefixSize i)).trans_lt (lim.succ_lt (lt i))
  refine assemble_plate b W (fun _ _ hx => hx.1)
    (few_blocks (fun i j _ hi hj => unique i j (hi.2.symm.trans hj.2)))
    (fun i => small _ (smallW i)) seat inj (fun p => {p.2.val}) ?_ ?_ ?_
  · intro p
    exact (mk_singleton _).trans_le (one_lt_aleph0.trans aleph0_lt_boundingNumber).le
  · intro p T hT
    rw [mem_singleton_iff.mp hT]
    obtain ⟨sub,ot⟩ := row p.1 _ p.2.property
    refine ⟨fun x hx => ?_,ot⟩
    exact lt_of_not_ge fun le => (Order.lt_succ _).not_ge
      ((atSeat p).2.ge.trans ((mono le).trans (sub hx).2))
  intro X inc ot dispersed
  have card : #X = ℵ₁ := (congrArg Ordinal.card ot).trans (card_ord _)
  obtain ⟨x,hx,count⟩ := ShelahGuessing.first_segment (aleph0_lt_aleph_one.trans_eq card.symm)
  obtain ⟨i,hi⟩ := rep x (inc hx)
  have sub : X ∩ Iio x ⊆ U i := fun _ hy =>
    ⟨inc hy.1,(mono (mem_Iio.mp hy.2).le).trans_eq hi.symm⟩
  obtain ⟨Z,hZ,many⟩ := hit i _ sub (aleph0_le_mk_set.mp count.ge)
  let p : Σ i, Q i := ⟨i,Z,hZ⟩
  refine ⟨p,(atSeat p).1,?_,Z,mem_singleton _,many.mono
    (inter_subset_inter_right _ inter_subset_left)⟩
  obtain ⟨j,hj⟩ := rep (seat p) (atSeat p).1
  by_contra! bad
  have cover : X ⊆ (X ∩ Iio x) ∪ ((X ∩ W i) ∪ (X ∩ W j)) := by
    intro y hy
    rcases lt_or_ge y x with lt | le
    · exact Or.inl ⟨hy,lt⟩
    have highRank : rank i.val ≤ rank y := hi.le.trans (mono le)
    rcases highRank.eq_or_lt with e | gt
    · exact Or.inr (Or.inl ⟨hy,inc hy,e.symm⟩)
    have same : rank y = rank (seat p) := le_antisymm (mono (bad y hy))
      ((atSeat p).2.le.trans (Order.succ_le_of_lt gt))
    exact Or.inr (Or.inr ⟨hy,inc hy,same.trans hj.symm⟩)
  have pair := (mk_union_le (X ∩ W i) (X ∩ W j)).trans_lt
    (add_lt_of_lt aleph0_lt_aleph_one.le ((dispersed i).trans_eq b) ((dispersed j).trans_eq b))
  exact card.not_lt (((mk_le_mk_of_subset cover).trans (mk_union_le _ _)).trans_lt
    (add_lt_of_lt aleph0_lt_aleph_one.le (count.trans_lt aleph0_lt_aleph_one) pair))

end InfinitaryCombinatorics.MADTheory.ShelahPlate
