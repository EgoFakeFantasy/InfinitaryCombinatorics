import InfinitaryCombinatorics.MAD.PlateAssembly

/-!
# Arbitrary orders of a fixed cardinality

Partition an order into intervals of length at most the initial ordinal
of its cardinality. An ω₁-test dispersed across the intervals leaves
room for an entire interval between a point bounding the successful
row and a later point of the test. Hence even an untimed meeting
family suffices for this part of the argument.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants PCF
open scoped Ordinal
variable {Y : Set SIndex} {μ : Cardinal.{0}}

private theorem short_intervals (inf : ℵ₀ ≤ μ) (size : #Y = μ) :
    ∃ (R : Set SIndex) (W : R → Set SIndex),
      (∀ i, W i ⊆ Y) ∧ (∀ i j x, x ∈ W i → x ∈ W j → i = j) ∧
      (∀ i, #(W i) < μ ∨ InitialOrder (W i) μ) ∧
      ∀ x ∈ Y, ∃ i, ∀ y ∈ Y, x ≤ y → #(Y ∩ Icc x y : Set SIndex) < μ → y ∈ W i := by
  let near (x y : SIndex) := #(Y ∩ Icc x y : Set SIndex) < μ
  have trans {x y z} (h : near x y) (k : near y z) : near x z := by
    have sub : Y ∩ Icc x z ⊆ (Y ∩ Icc x y) ∪ (Y ∩ Icc y z) := by
      rintro v ⟨hv,l,u⟩
      rcases le_total v y with p | p
      · exact Or.inl ⟨hv,l,p⟩
      exact Or.inr ⟨hv,p,u⟩
    exact ((mk_le_mk_of_subset sub).trans (mk_union_le _ _)).trans_lt
      (add_lt_of_lt inf h k)
  let R := {i ∈ Y | ∀ j ∈ Y, j < i → ¬ near j i}
  let W (i : R) := {x ∈ Y | i.val ≤ x ∧ near i.val x}
  have cmp (i j : R) (x) (a : x ∈ W i) (c : x ∈ W j) : j.val ≤ i.val := by
    by_contra! l
    exact j.property.2 _ i.property.1 l
      ((mk_le_mk_of_subset (inter_subset_inter_right _ (Icc_subset_Icc_right c.2.1))).trans_lt a.2.2)
  refine ⟨R,W,fun _ _ h => h.1,fun i j x a c =>
    Subtype.ext (le_antisymm (cmp j i x c a) (cmp i j x a c)),?_,?_⟩
  · intro i
    have le : #(W i) ≤ μ :=
      (mk_le_mk_of_subset (show W i ⊆ Y from fun _ h => h.1)).trans_eq size
    rcases le.lt_or_eq with l | e
    · exact Or.inl l
    right
    refine ⟨e,fun x hx => ?_⟩
    have sub : W i ∩ Iio x ⊆ Y ∩ Icc i.val x :=
      fun _ h => ⟨h.1.1,h.1.2.1,(mem_Iio.mp h.2).le⟩
    exact (mk_le_mk_of_subset sub).trans_lt hx.2.2
  intro x hx
  have self : near x x := (mk_le_mk_of_subset
    (show Y ∩ Icc x x ⊆ Icc x x from inter_subset_right)).trans_lt
    (by rw [Icc_self,mk_singleton]; exact one_lt_aleph0.trans_le inf)
  obtain ⟨i,hi,least⟩ := wellFounded_lt.has_min {j ∈ Y | j ≤ x ∧ near j x} ⟨x,hx,le_rfl,self⟩
  have root : i ∈ R := ⟨hi.1,fun j hj lt s =>
    least j ⟨hj,lt.le.trans hi.2.1,trans s hi.2.2⟩ lt⟩
  exact ⟨⟨i,root⟩,fun _ hy le h => ⟨hy,hi.2.1.trans le,trans hi.2.2 h⟩⟩

private theorem first_positions {U : Set SIndex} (big : μ ≤ #U) :
    μ ≤ #{x ∈ U | #(U ∩ Iio x : Set SIndex) < μ} := by
  by_cases existsLong : ∃ t ∈ U, μ ≤ #(U ∩ Iio t : Set SIndex)
  · obtain ⟨x,hx,least⟩ := wellFounded_lt.has_min
      {t ∈ U | μ ≤ #(U ∩ Iio t : Set SIndex)} existsLong
    apply hx.2.trans
    exact mk_le_mk_of_subset fun t ht =>
      ⟨ht.1,lt_of_not_ge fun h => least t ⟨ht.1,h⟩ ht.2⟩
  push Not at existsLong
  exact big.trans (mk_le_mk_of_subset fun t ht => ⟨ht,existsLong t ht⟩)

theorem parallel_of_initial_orders (b : boundingNumber = ℵ₁)
    (low : boundingNumber ≤ μ) (size : #Y = μ) (meet : ShelahGuessing.H ℵ₁ μ)
    (small : ∀ W : Set SIndex, #W < μ → Parallel W)
    (full : ∀ W : Set SIndex, InitialOrder W μ → Parallel W) : Parallel Y := by
  have inf := aleph0_lt_boundingNumber.le.trans low
  obtain ⟨R,W,sub,uniq,kind,close⟩ := short_intervals inf size
  obtain ⟨Q,num,rows,hit⟩ := hitAt_of_meeting low meet size.le
  let after (Z : Set SIndex) := {y ∈ Y | Z ⊆ Iio y}
  let F := {Z ∈ Q | μ ≤ #(after Z)}
  let room (Z : F) := {y ∈ after Z.val | #(after Z.val ∩ Iio y : Set SIndex) < μ}
  have few : #F ≤ μ := (mk_le_mk_of_subset (sep_subset _ _)).trans num
  obtain ⟨seat,inj,place⟩ := distinct_representatives room
    (fun Z => few.trans (first_positions Z.property.2))
  refine assemble_plate b W sub (few_blocks uniq)
    (fun i => (kind i).elim (small _) (full _)) seat inj (fun Z => {Z.val}) ?_ ?_ ?_
  · intro Z
    exact (mk_singleton _).trans_le (one_lt_aleph0.trans aleph0_lt_boundingNumber).le
  · intro Z T hT
    rw [mem_singleton_iff.mp hT]
    exact ⟨(place Z).1.2,(rows _ Z.property.1).2⟩
  intro X inc ot dispersed
  have card : #X = ℵ₁ := (congrArg Ordinal.card ot).trans (card_ord _)
  obtain ⟨Z,hZ,many⟩ := hit X inc card.ge
  obtain ⟨x,hx,bound⟩ := row_below_test ot (rows Z hZ).2 many
  obtain ⟨i,inside⟩ := close x (inc hx)
  have far : ∃ t ∈ X, x ≤ t ∧ μ ≤ #(Y ∩ Icc x t : Set SIndex) := by
    by_contra! bad
    have cover : X ⊆ (X ∩ Iio x) ∪ (X ∩ W i) := by
      intro y hy
      rcases lt_or_ge y x with l | l
      · exact Or.inl ⟨hy,l⟩
      exact Or.inr ⟨hy,inside y (inc hy) l (bad y hy l)⟩
    have short : #(X ∩ Iio x : Set SIndex) < ℵ₁ := by
      have l := lt_ord.mp ((Ordinal.typein_lt_type LT.lt (⟨x,hx⟩ : X)).trans_eq ot)
      exact (mk_sep X (· < x)).trans_lt l
    exact card.not_lt (((mk_le_mk_of_subset cover).trans (mk_union_le _ _)).trans_lt
      (add_lt_of_lt aleph0_lt_aleph_one.le short ((dispersed i).trans_eq b)))
  obtain ⟨t,ht,_,large⟩ := far
  have part : Y ∩ Icc x t ⊆ after Z :=
    fun _ h => ⟨h.1,bound.trans (Iio_subset_Iio h.2.1)⟩
  let m : F := ⟨Z,hZ,large.trans (mk_le_mk_of_subset part)⟩
  refine ⟨m,(place m).1.1,⟨t,ht,?_⟩,Z,mem_singleton _,many⟩
  by_contra! late
  have cover : Y ∩ Icc x t ⊆ insert (seat m) (after Z ∩ Iio (seat m)) := by
    intro y hy
    rcases (hy.2.2.trans late).eq_or_lt with eq | lt
    · exact Or.inl eq
    exact Or.inr ⟨part hy,lt⟩
  exact large.not_gt (((mk_le_mk_of_subset cover).trans mk_insert_le).trans_lt
    (add_lt_of_lt inf (place m).2 (one_lt_aleph0.trans_le inf)))

end InfinitaryCombinatorics.MADTheory.ShelahPlate
