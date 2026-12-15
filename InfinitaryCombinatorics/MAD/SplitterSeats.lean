import InfinitaryCombinatorics.MAD.ColumnTests

/-!
# Scheduling splitting tests at a singular or regular stage

Use intervals of size strictly below 𝔟, **separately for each
test**. We do not require 𝔟 many tests to have a common upper
bound in such an interval. This is the placement step of the
Shelah construction in Guzmán, section 7. No regularity of
the splitting number is used.
-/
namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants

structure Placement where
  seat : SIndex × Option BIndex ↪ SIndex
  later (q) : q.1 < seat q
  short (q) : #(Icc q.1 (seat q)) < boundingNumber

private def block (i : SIndex) : Set SIndex :=
  {j | i ≤ j ∧ #(Icc i j) < boundingNumber}

private theorem self_block (i : SIndex) : i ∈ block i := by
  refine ⟨le_rfl,?_⟩
  rw [Icc_self,mk_singleton]
  exact one_lt_aleph0.trans aleph0_lt_boundingNumber

private theorem block_size (bs : boundingNumber < R0.splittingNumber) (i : SIndex) :
    #(block i) = boundingNumber := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨x,hx⟩ := Ordinal.typein_surj ((· < ·) : block i → block i → Prop)
      ((ord_lt_ord.mpr h).trans_le (ord_le_type _))
    have t : #(Iio x) ≤ #(Icc i x.val) := mk_le_of_injective
      (f := fun a : Iio x => (⟨a.val.val,a.val.property.1,
        le_of_lt (show a.val.val < x.val from a.property)⟩ : Icc i x.val))
      (fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun v : Icc i x.val => v.val) e)))
    have u : #(Iio x) = boundingNumber :=
      (congrArg Ordinal.card hx).trans (card_ord _)
    exact x.property.2.not_ge (u ▸ t)
  · by_contra! h
    let bad := Ici i \ block i
    have e : bad.Nonempty := by
      by_contra w
      have s : (univ : Set SIndex) ⊆ Iio i ∪ block i := fun j _ =>
        or_iff_not_imp_left.mpr fun l => not_not.mp fun q => w ⟨j,mem_Ici.mpr (le_of_not_gt l),q⟩
      have t := ((mk_le_mk_of_subset s).trans (mk_union_le _ _)).trans_lt
        (add_lt_of_lt (aleph0_lt_boundingNumber.le.trans bs.le)
          ((mk_Iio_lt i (by rw [mk_ord_toType,Ordinal.type_toType])).trans_eq (mk_ord_toType _))
          (h.trans bs))
      simp only [mk_univ,mk_ord_toType,lt_self_iff_false] at t
    let j := wellFounded_lt.min bad e
    have u : j ∈ bad := wellFounded_lt.min_mem bad e
    have r : Icc i j ⊆ insert j (block i) := by
      intro k w
      rcases w.2.eq_or_lt with r | r
      · exact Or.inl r
      exact Or.inr (not_not.mp fun q => r.not_ge (wellFounded_lt.min_le (s := bad) (x := k) ⟨w.1,q⟩))
    exact u.2 ⟨u.1,((mk_le_mk_of_subset r).trans mk_insert_le).trans_lt
      (add_lt_of_lt aleph0_lt_boundingNumber.le h
        (one_lt_aleph0.trans aleph0_lt_boundingNumber))⟩

private noncomputable def start (i : SIndex) : SIndex :=
  wellFounded_lt.min {j | i ∈ block j} ⟨i,self_block i⟩

private theorem mem_start (i : SIndex) : i ∈ block (start i) :=
  wellFounded_lt.min_mem {j | i ∈ block j} ⟨i,self_block i⟩

private theorem start_eq {i j : SIndex} (l : i ≤ j) (h : j ∈ block (start i)) :
    start j = start i := by
  have e : start j ≤ start i := wellFounded_lt.min_le (s := {a | j ∈ block a}) (x := start i) h
  have w : i ∈ block (start j) := ⟨e.trans (mem_start i).1,
    (mk_le_mk_of_subset (Icc_subset_Icc_right l)).trans_lt (mem_start j).2⟩
  exact le_antisymm e (wellFounded_lt.min_le (s := {a | i ∈ block a}) (x := start j) w)

private abbrev Seats (j : SIndex) := (block j × Option BIndex) × BIndex

private theorem embed_seats (bs : boundingNumber < R0.splittingNumber) (j : SIndex) :
    Nonempty (Seats j ↪ block j) := by
  change #(Seats j) ≤ #(block j)
  unfold Seats
  rw [mk_prod,mk_prod,mk_option]
  simp only [lift_id,block_size bs, show #BIndex = boundingNumber from mk_ord_toType _,
    Cardinal.add_eq_left aleph0_lt_boundingNumber.le
      (one_lt_aleph0.trans aleph0_lt_boundingNumber).le,
    mul_eq_max aleph0_lt_boundingNumber.le aleph0_lt_boundingNumber.le,max_self,le_refl]

private noncomputable def atSeat (e : ∀ j, Seats j ↪ block j)
    (q : SIndex × Option BIndex) (t : BIndex) : SIndex :=
  (e (start q.1) ((⟨q.1,mem_start q.1⟩,q.2),t)).val

private theorem read_seat (e : ∀ j, Seats j ↪ block j) (p q : SIndex × Option BIndex)
    (a b : BIndex) (eq : start p.1 = start q.1) (h : atSeat e p a = atSeat e q b) :
    p = q := by
  have aux {i j : SIndex} (hi : p.1 ∈ block i) (hj : q.1 ∈ block j) (u : i = j)
      (r : (e i ((⟨p.1,hi⟩,p.2),a)).val = (e j ((⟨q.1,hj⟩,q.2),b)).val) : p = q := by
    subst j
    have t := (e i).injective (Subtype.ext r)
    exact Prod.ext (congrArg (fun x : Seats i => x.1.1.val) t)
      (congrArg (fun x : Seats i => x.1.2) t)
  exact aux (mem_start _) (mem_start _) eq h

theorem exists_placement (bs : boundingNumber < R0.splittingNumber) : Nonempty Placement := by
  let e := fun j => Classical.choice (embed_seats bs j)
  have mem (q : SIndex × Option BIndex) (u : BIndex) :
      atSeat e q u ∈ block (start q.1) :=
    (e (start q.1) ((⟨q.1,mem_start q.1⟩,q.2),u)).property
  have avail (q : SIndex × Option BIndex) : ∃ t, q.1 < atSeat e q t := by
    by_contra! h
    have l : #BIndex ≤ #(Icc (start q.1) q.1) := by
      apply mk_le_of_injective
        (f := fun u => (⟨atSeat e q u,(mem q u).1,h u⟩ : Icc (start q.1) q.1))
      intro a b hab
      have u : (((⟨q.1,mem_start _⟩,q.2),a) : Seats (start q.1)) = ((⟨q.1,mem_start _⟩,q.2),b) :=
        (e (start q.1)).injective (Subtype.ext
          (congrArg (fun v : Icc (start q.1) q.1 => v.val) hab))
      exact congrArg Prod.snd u
    exact (mem_start q.1).2.not_ge ((mk_ord_toType _).symm.le.trans l)
  choose t ht using avail
  have id (q) := start_eq (ht q).le (mem q (t q))
  refine ⟨⟨⟨fun q => atSeat e q (t q),?_⟩,ht,?_⟩⟩
  · intro p q h
    exact read_seat e p q (t p) (t q)
      ((id p).symm.trans ((congrArg start h).trans (id q))) h
  · intro q
    exact (mk_le_mk_of_subset (Icc_subset_Icc_left (mem_start q.1).1)).trans_lt
      (mem q (t q)).2

/-- The sequence formulation of P(𝔟,𝔰). Outside the useful rows
there is no requirement; a row witnessing the prediction has
order type ω and lies strictly below its own index. -/
def Valid (U : SIndex → ℕ → SIndex) (i : SIndex) : Prop :=
  StrictMono (U i) ∧ ∀ n, U i n < i

def Meeting (U : SIndex → ℕ → SIndex) : Prop :=
  ∀ X : BIndex → SIndex, StrictMono X →
    ∃ i, Valid U i ∧ (∃ j, i < X j) ∧ (range (U i) ∩ range X).Infinite

variable {U : SIndex → ℕ → SIndex}

theorem Meeting.capture (H : Meeting U) (Y : Set SIndex) (hy : boundingNumber ≤ #Y) :
    ∃ X : BIndex → SIndex, StrictMono X ∧ range X ⊆ Y ∧
      ∃ i, Valid U i ∧ (∃ j, i < X j) ∧ (range (U i) ∩ range X).Infinite := by
  have h : Ordinal.type ((· < ·) : BIndex → BIndex → Prop) ≤
      Ordinal.type ((· < ·) : Y → Y → Prop) := by
    rw [Ordinal.type_toType]
    exact (ord_le_ord.mpr hy).trans (ord_le_type _)
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp h
  let X := fun j => (e j).val
  have mono : StrictMono X := fun _ _ l => e.map_rel_iff.mpr l
  exact ⟨X,mono,range_subset_iff.mpr (fun j => (e j).property),H X mono⟩

theorem Meeting.capture_late (H : Meeting U) (P : Placement) (Y : Set SIndex)
    (hy : boundingNumber ≤ #Y) :
    ∃ i, Valid U i ∧ (∀ k, ∃ y ∈ Y, P.seat (i,k) < y) ∧ (range (U i) ∩ Y).Infinite := by
  obtain ⟨X,m,l,i,h,⟨j,w⟩,d⟩ := H.capture Y hy
  refine ⟨i,h,fun k => ?_,d.mono (inter_subset_inter_right _ l)⟩
  by_contra! q
  have small : (univ : Set BIndex) ⊆ Iio j ∪ X ⁻¹' Icc i (P.seat (i,k)) := by
    intro t _
    rcases lt_or_ge t j with e | e
    · exact Or.inl e
    exact Or.inr ⟨w.le.trans (m.monotone e),q _ (l (mem_range_self t))⟩
  have u := ((mk_le_mk_of_subset small).trans (mk_union_le _ _)).trans_lt
    (add_lt_of_lt aleph0_lt_boundingNumber.le
      ((mk_Iio_lt j (by rw [mk_ord_toType,Ordinal.type_toType])).trans_eq (mk_ord_toType _))
      ((mk_le_of_injective (f := fun t : X ⁻¹' Icc i (P.seat (i,k)) =>
          (⟨X t.val,t.property⟩ : Icc i (P.seat (i,k))))
        (fun _ _ e => Subtype.ext (m.injective (congrArg Subtype.val e)))).trans_lt
        (P.short (i,k))))
  simp only [mk_univ,mk_ord_toType,lt_self_iff_false] at u

end InfinitaryCombinatorics.MADTheory.ShelahPlate
