import InfinitaryCombinatorics.MAD.FiniteAlephMasks

/-!
# Decomposing a successor-sized initial order into planks

The planks have type κ, and each prefix before a plank has
size at most κ. A set of size at least 𝔟 either concentrates
on one plank or has a whole spare plank between an infinite
initial sample and a later point.
-/

namespace InfinitaryCombinatorics.MADTheory.ShelahPlate
open Set Cardinal Invariants

def InitialOrder (Y : Set SIndex) (κ : Cardinal.{0}) : Prop :=
  #Y = κ ∧ ∀ j ∈ Y, #↥(Y ∩ Iio j) < κ

structure Planks (Y : Set SIndex) (κ : Cardinal.{0}) where
  roots : Set SIndex
  slab : SIndex → Set SIndex
  mem : ∀ i ∈ roots, i ∈ Y
  sub : ∀ i ∈ roots, slab i ⊆ Y
  ge : ∀ i ∈ roots, ∀ x ∈ slab i, i ≤ x
  full : ∀ i ∈ roots, InitialOrder (slab i) κ
  cover : ∀ x ∈ Y, ∃ i ∈ roots, x ∈ slab i
  before : ∀ i ∈ roots, ∀ j ∈ roots, i < j → ∀ x ∈ slab i, x < j

variable {κ : Cardinal.{0}} {Y : Set SIndex}

private def plank (Y : Set SIndex) (κ : Cardinal.{0}) (i : SIndex) :=
  {j ∈ Y | i ≤ j ∧ #↥(Y ∩ Icc i j) < κ}

private theorem plank_self (inf : ℵ₀ ≤ κ) {i} (m : i ∈ Y) : i ∈ plank Y κ i :=
  ⟨m,le_rfl,((mk_le_mk_of_subset (show Y ∩ Icc i i ⊆ Icc i i from inter_subset_right)).trans_eq
    (by rw [Icc_self,mk_singleton])).trans_lt (one_lt_aleph0.trans_le inf)⟩

private theorem plank_order (inf : ℵ₀ ≤ κ) (ord : InitialOrder Y (Order.succ κ))
    {i : SIndex} (m : i ∈ Y) : InitialOrder (plank Y κ i) κ := by
  have left (x) (h : x ∈ plank Y κ i) : #↥(plank Y κ i ∩ Iio x) < κ := by
    have sub : plank Y κ i ∩ Iio x ⊆ Y ∩ Icc i x := fun _ r =>
      ⟨r.1.1,r.1.2.1,(show _ < x from r.2).le⟩
    exact (mk_le_mk_of_subset sub).trans_lt h.2.2
  refine ⟨le_antisymm ?_ ?_,left⟩
  · by_contra! high
    obtain ⟨x,e⟩ := Ordinal.typein_surj
      ((· < ·) : plank Y κ i → plank Y κ i → Prop)
      ((ord_lt_ord.mpr high).trans_le (ord_le_type _))
    have w : #(Iio x) = κ := (congrArg Ordinal.card e).trans (card_ord _)
    have z : #(Iio x) ≤ #↥(plank Y κ i ∩ Iio x.val) :=
      mk_le_of_injective (f := fun y : Iio x =>
        (⟨y.val.val,y.val.property,y.property⟩ : ↥(plank Y κ i ∩ Iio x.val)))
        (fun _ _ t => Subtype.ext (Subtype.ext
          (congrArg (fun z : ↥(plank Y κ i ∩ Iio x.val) => z.val) t)))
    exact (left _ x.property).not_ge (w.symm.le.trans z)
  · by_contra! low
    let Z := (Y ∩ Ici i) \ plank Y κ i
    have ne : Z.Nonempty := by
      by_contra h
      have s : Y ⊆ (Y ∩ Iio i) ∪ plank Y κ i := by
        intro j r
        rcases lt_or_ge j i with a | a
        · exact Or.inl ⟨r,a⟩
        exact Or.inr (not_not.mp fun u => h ⟨j,⟨r,a⟩,u⟩)
      have u := ((mk_le_mk_of_subset s).trans (mk_union_le _ _)).trans_lt
        (add_lt_of_lt (inf.trans (Order.lt_succ κ).le) (ord.2 i m)
          (low.trans (Order.lt_succ κ)))
      exact u.ne ord.1
    obtain ⟨j,w,l⟩ := wellFounded_lt.has_min Z ne
    have sub : Y ∩ Icc i j ⊆ insert j (plank Y κ i) := by
      rintro k ⟨a,b,c⟩
      rcases c.eq_or_lt with d | d
      · exact Or.inl d
      exact Or.inr (not_not.mp fun t => l k ⟨⟨a,b⟩,t⟩ d)
    exact w.2 ⟨w.1.1,w.1.2,((mk_le_mk_of_subset sub).trans mk_insert_le).trans_lt
      (add_lt_of_lt inf low (one_lt_aleph0.trans_le inf))⟩

private theorem plank_trans (inf : ℵ₀ ≤ κ) {i j k}
    (h : j ∈ plank Y κ i) (w : k ∈ plank Y κ j) : k ∈ plank Y κ i := by
  have s : Y ∩ Icc i k ⊆ (Y ∩ Icc i j) ∪ (Y ∩ Icc j k) := by
    rintro x ⟨r,t,p⟩
    rcases le_total x j with a | a
    · exact Or.inl ⟨r,t,a⟩
    exact Or.inr ⟨r,a,p⟩
  exact ⟨w.1,h.2.1.trans w.2.1,((mk_le_mk_of_subset s).trans (mk_union_le _ _)).trans_lt
    (add_lt_of_lt inf h.2.2 w.2.2)⟩

theorem planks_exist (inf : ℵ₀ ≤ κ) (ord : InitialOrder Y (Order.succ κ)) :
    Nonempty (Planks Y κ) := by
  let R := {i ∈ Y | ∀ j ∈ Y, i ∈ plank Y κ j → i ≤ j}
  refine ⟨⟨R,plank Y κ,fun _ r => r.1,fun _ _ _ p => p.1,
    fun _ _ _ p => p.2.1,fun _ r => plank_order inf ord r.1,?_,?_⟩⟩
  · intro x m
    obtain ⟨i,a,b⟩ := wellFounded_lt.has_min {i ∈ Y | x ∈ plank Y κ i}
      ⟨x,m,plank_self inf m⟩
    exact ⟨i,⟨a.1,fun j w r => le_of_not_gt (b j ⟨w,plank_trans inf r a.2⟩)⟩,a.2⟩
  intro i a j b l x d
  apply lt_of_not_ge
  intro e
  exact l.not_ge (b.2 i a.1 ⟨b.1,l.le,
    (mk_le_mk_of_subset (inter_subset_inter_right _ (Icc_subset_Icc_right e))).trans_lt d.2.2⟩)

theorem Planks.unique (P : Planks Y κ) {i j x}
    (a : i ∈ P.roots) (b : j ∈ P.roots)
    (v : x ∈ P.slab i) (w : x ∈ P.slab j) : i = j := by
  rcases lt_trichotomy i j with l | l | l
  · exact ((P.before i a j b l x v).not_ge (P.ge j b x w)).elim
  · exact l
  exact ((P.before j b i a l x w).not_ge (P.ge i a x v)).elim

theorem initial_sample {X : Set SIndex} (h : boundingNumber ≤ #X) :
    ∃ z ∈ X, (X ∩ Iio z).Infinite ∧ #↥(X ∩ Iio z) < boundingNumber := by
  have bound {T : Set SIndex} (d : T.Infinite) (p : ∀ x ∈ T, (T ∩ Iio x).Finite) :
      #T < boundingNumber := by
    have e : #T = ℵ₀ := (congrArg Ordinal.card (thin_type_omega d p)).trans Ordinal.card_omega0
    exact e.trans_lt aleph0_lt_boundingNumber
  have ne : {z ∈ X | (X ∩ Iio z).Infinite}.Nonempty := by
    by_contra w
    have u : X.Infinite := fun t =>
      (lt_aleph0_iff_set_finite.mpr t).not_ge (aleph0_lt_boundingNumber.le.trans h)
    exact h.not_gt (bound u fun x m => not_infinite.mp fun d => w ⟨x,m,d⟩)
  obtain ⟨z,p,m⟩ := wellFounded_lt.has_min _ ne
  refine ⟨z,p.1,p.2,bound p.2 ?_⟩
  intro x r
  exact (not_infinite.mp (show ¬ (X ∩ Iio x).Infinite from fun b =>
    m x ⟨r.1,b⟩ r.2)).subset (inter_subset_inter_left _ inter_subset_left)

theorem successor_bracket (P : Planks Y κ) {X : Set SIndex} (u : X ⊆ Y)
    (h : boundingNumber ≤ #X)
    (small : ∀ i ∈ P.roots, #↥(X ∩ P.slab i) < boundingNumber) :
    ∃ j ∈ P.roots, (X ∩ Iio j).Infinite ∧ ∃ t ∈ X, ∀ y ∈ P.slab j, y < t := by
  obtain ⟨z,m,w,r⟩ := initial_sample h
  obtain ⟨i,a,v⟩ := P.cover z (u m)
  let E := (X ∩ Iio z) ∪ (X ∩ P.slab i)
  have l : #E < boundingNumber :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_lt_boundingNumber.le r (small i a))
  have get {Z : Set SIndex} (q : #Z < boundingNumber) : ∃ t ∈ X, t ∉ Z := by
    by_contra! no
    exact (h.trans (mk_le_mk_of_subset (show X ⊆ Z from no))).not_gt q
  have step {t j} (e : t ∈ X) (b : t ∉ E) (c : j ∈ P.roots) (d : t ∈ P.slab j) :
      z < j := by
    rcases lt_trichotomy i j with k | k | k
    · exact P.before i a j c k z v
    · subst j
      exact (b (Or.inr ⟨e,d⟩)).elim
    exact (b (Or.inl ⟨e,(P.before j c i a k t d).trans_le (P.ge i a z v)⟩)).elim
  obtain ⟨t,e,g⟩ := get l
  obtain ⟨j,b,d⟩ := P.cover t (u e)
  obtain ⟨s,e',g'⟩ := get ((mk_union_le E (X ∩ P.slab j)).trans_lt
    (add_lt_of_lt aleph0_lt_boundingNumber.le l (small j b)))
  obtain ⟨k,c,d'⟩ := P.cover s (u e')
  rcases lt_trichotomy j k with o | o | o
  · exact ⟨j,b,w.mono (inter_subset_inter_right _ (Iio_subset_Iio (step e g b d).le)),
      s,e',fun y h => (P.before j b k c o y h).trans_le (P.ge k c s d')⟩
  · subst k
    exact (g' (Or.inr ⟨e',d'⟩)).elim
  have z' := step e' (fun r => g' (Or.inl r)) c d'
  exact ⟨k,c,w.mono (inter_subset_inter_right _ (Iio_subset_Iio z'.le)),
    t,e,fun y h => (P.before k c j b o y h).trans_le (P.ge j b t d)⟩

end InfinitaryCombinatorics.MADTheory.ShelahPlate
