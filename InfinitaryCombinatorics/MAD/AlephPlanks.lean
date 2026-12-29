import InfinitaryCombinatorics.MAD.FiniteAlephMasks

/-!
# Decomposing initial orders into planks

At a successor κ⁺ every plank can have type κ. For arbitrary size
above 𝔟 we allow the width to grow with the size of the preceding
prefix. Both constructions use the same least-root argument.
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

private theorem plank_order {μ : Cardinal.{0}} (inf : ℵ₀ ≤ κ) (lt : κ < μ) (ord : InitialOrder Y μ)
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
        (add_lt_of_lt (inf.trans lt.le) (ord.2 i m) (low.trans lt))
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

/-- The least starting point covering a given point is a root. The
width can vary, provided it does not increase within a plank. -/
private theorem plank_roots (Y : Set SIndex) (size : SIndex → Cardinal.{0})
    (inf : ∀ i, ℵ₀ ≤ size i)
    (step : ∀ i j, j ∈ plank Y (size i) i → size j ≤ size i) :
    ∃ R : Set SIndex, R ⊆ Y ∧ (∀ x ∈ Y, ∃ i ∈ R, x ∈ plank Y (size i) i) ∧
      ∀ i ∈ R, ∀ j ∈ R, i < j → ∀ x ∈ plank Y (size i) i, x < j := by
  let R := {i ∈ Y | ∀ j ∈ Y, i ∈ plank Y (size j) j → i ≤ j}
  refine ⟨R,fun _ r => r.1,?_,?_⟩
  · intro x m
    obtain ⟨i,a,b⟩ := wellFounded_lt.has_min {i ∈ Y | x ∈ plank Y (size i) i}
      ⟨x,m,plank_self (inf x) m⟩
    refine ⟨i,⟨a.1,?_⟩,a.2⟩
    intro j w r
    have t : x ∈ plank Y (size j) i :=
      ⟨a.2.1,a.2.2.1,a.2.2.2.trans_le (step j i r)⟩
    exact le_of_not_gt (b j ⟨w,plank_trans (inf j) r t⟩)
  intro i a j b l x d
  apply lt_of_not_ge
  intro e
  exact l.not_ge (b.2 i a.1 ⟨b.1,l.le,
    (mk_le_mk_of_subset (inter_subset_inter_right _ (Icc_subset_Icc_right e))).trans_lt d.2.2⟩)

theorem planks_exist (inf : ℵ₀ ≤ κ) (ord : InitialOrder Y (Order.succ κ)) :
    Nonempty (Planks Y κ) := by
  obtain ⟨R,sub,cover,before⟩ :=
    plank_roots Y (fun _ => κ) (fun _ => inf) (fun _ _ _ => le_rfl)
  exact ⟨⟨R,plank Y κ,fun _ r => sub r,fun _ _ _ p => p.1,fun _ _ _ p => p.2.1,
    fun _ r => plank_order inf (Order.lt_succ κ) ord (sub r),cover,before⟩⟩

theorem Planks.unique (P : Planks Y κ) {i j x}
    (a : i ∈ P.roots) (b : j ∈ P.roots)
    (v : x ∈ P.slab i) (w : x ∈ P.slab j) : i = j := by
  rcases lt_trichotomy i j with l | l | l
  · exact ((P.before i a j b l x v).not_ge (P.ge j b x w)).elim
  · exact l
  exact ((P.before j b i a l x w).not_ge (P.ge i a x v)).elim

/-- A partition into initial orders of smaller size. Each size bounds
the whole prefix preceding its root and is at least 𝔟. -/
structure VariablePlanks (Y : Set SIndex) where
  roots : Set SIndex
  slab : SIndex → Set SIndex
  size : SIndex → Cardinal.{0}
  mem : ∀ i ∈ roots, i ∈ Y
  sub : ∀ i ∈ roots, slab i ⊆ Y
  ge : ∀ i ∈ roots, ∀ x ∈ slab i, i ≤ x
  full : ∀ i ∈ roots, InitialOrder (slab i) (size i)
  cover : ∀ x ∈ Y, ∃ i ∈ roots, x ∈ slab i
  before : ∀ i ∈ roots, ∀ j ∈ roots, i < j → ∀ x ∈ slab i, x < j
  lower : ∀ i ∈ roots, boundingNumber ≤ size i
  prefix_le : ∀ i ∈ roots, #↥(Y ∩ Iio i) ≤ size i
  smaller : ∀ i ∈ roots, size i < #Y

theorem VariablePlanks.unique (P : VariablePlanks Y) {i j x}
    (a : i ∈ P.roots) (b : j ∈ P.roots)
    (v : x ∈ P.slab i) (w : x ∈ P.slab j) : i = j := by
  rcases lt_trichotomy i j with l | l | l
  · exact ((P.before i a j b l x v).not_ge (P.ge j b x w)).elim
  · exact l
  exact ((P.before j b i a l x w).not_ge (P.ge i a x v)).elim

/-- No regularity or successor assumption on μ is needed. The prefix at
any point of a plank fits into the union of the prefix at its root and
a segment strictly shorter than the chosen width. -/
theorem variable_planks_exist {μ : Cardinal.{0}} {Y : Set SIndex}
    (b : boundingNumber < μ) (a : InitialOrder Y μ) : Nonempty (VariablePlanks Y) := by
  let size (i : SIndex) := max boundingNumber #↥(Y ∩ Iio i)
  have lower (i) : boundingNumber ≤ size i := le_max_left _ _
  have pre (i) : #↥(Y ∩ Iio i) ≤ size i := le_max_right _ _
  have inf (i) : ℵ₀ ≤ size i := aleph0_lt_boundingNumber.le.trans (lower i)
  have small (i) (hi : i ∈ Y) : size i < μ := max_lt b (a.2 i hi)
  have step (i j) (h : j ∈ plank Y (size i) i) : size j ≤ size i := by
    have sub : Y ∩ Iio j ⊆ (Y ∩ Iio i) ∪ (Y ∩ Icc i j) := by
      rintro x ⟨m,l⟩
      rcases lt_or_ge x i with r | r
      · exact Or.inl ⟨m,r⟩
      exact Or.inr ⟨m,r,(show x < j from l).le⟩
    exact max_le (lower i) (((mk_le_mk_of_subset sub).trans (mk_union_le _ _)).trans
      ((add_le_add (pre i) h.2.2.le).trans_eq (Cardinal.add_eq_self (inf i))))
  obtain ⟨R,sub,cover,before⟩ := plank_roots Y size inf step
  exact ⟨⟨R,fun i => plank Y (size i) i,size,fun _ r => sub r,fun _ _ _ p => p.1,
    fun _ _ _ p => p.2.1,fun i r => plank_order (inf i) (small i (sub r)) a (sub r),
    cover,before,fun i _ => lower i,fun i _ => pre i,
    fun i r => (small i (sub r)).trans_eq a.1.symm⟩⟩

theorem initial_sample {X : Set SIndex} (h : boundingNumber ≤ #X) :
    ∃ z ∈ X, (X ∩ Iio z).Infinite ∧ #↥(X ∩ Iio z) < boundingNumber := by
  have bound {T : Set SIndex} (d : T.Infinite) (p : ∀ x ∈ T, (T ∩ Iio x).Finite) :
      #T < boundingNumber := by
    have e : #T = ℵ₀ := (congrArg Ordinal.card (thin_type_omega d p)).trans Ordinal.card_omega0
    exact e.trans_lt aleph0_lt_boundingNumber
  have ne : {z ∈ X | (X ∩ Iio z).Infinite}.Nonempty := by
    by_contra w
    have u : X.Infinite := fun t =>
      (mk_set_lt_aleph0_iff.mpr t).not_ge (aleph0_lt_boundingNumber.le.trans h)
    exact h.not_gt (bound u fun x m => not_infinite.mp fun d => w ⟨x,m,d⟩)
  obtain ⟨z,p,m⟩ := wellFounded_lt.has_min _ ne
  refine ⟨z,p.1,p.2,bound p.2 ?_⟩
  intro x r
  exact (not_infinite.mp (show ¬ (X ∩ Iio x).Infinite from fun b =>
    m x ⟨r.1,b⟩ r.2)).subset (inter_subset_inter_left _ inter_subset_left)

/-- Beyond a small initial segment, two points of X can be taken in
different planks. The earlier plank lies strictly before the later point.
Only the order and covering properties of the planks are used. -/
theorem plank_after_segment {roots : Set SIndex} {slab : SIndex → Set SIndex}
    (ge : ∀ i ∈ roots, ∀ x ∈ slab i, i ≤ x)
    (cover : ∀ x ∈ Y, ∃ i ∈ roots, x ∈ slab i)
    (before : ∀ i ∈ roots, ∀ j ∈ roots, i < j → ∀ x ∈ slab i, x < j)
    {X : Set SIndex} (u : X ⊆ Y) (h : boundingNumber ≤ #X)
    (small : ∀ i ∈ roots, #↥(X ∩ slab i) < boundingNumber)
    {z : SIndex} (m : z ∈ X) (r : #↥(X ∩ Iio z) < boundingNumber) :
    ∃ j ∈ roots, z < j ∧ ∃ t ∈ X, ∀ y ∈ slab j, y < t := by
  obtain ⟨i,a,v⟩ := cover z (u m)
  let E := (X ∩ Iio z) ∪ (X ∩ slab i)
  have l : #E < boundingNumber :=
    (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_lt_boundingNumber.le r (small i a))
  have get {Z : Set SIndex} (q : #Z < boundingNumber) : ∃ t ∈ X, t ∉ Z := by
    by_contra! no
    exact (h.trans (mk_le_mk_of_subset (show X ⊆ Z from no))).not_gt q
  have step {t j} (e : t ∈ X) (b : t ∉ E) (c : j ∈ roots) (d : t ∈ slab j) :
      z < j := by
    rcases lt_trichotomy i j with k | k | k
    · exact before i a j c k z v
    · subst j
      exact (b (Or.inr ⟨e,d⟩)).elim
    exact (b (Or.inl ⟨e,(before j c i a k t d).trans_le (ge i a z v)⟩)).elim
  obtain ⟨t,e,g⟩ := get l
  obtain ⟨j,b,d⟩ := cover t (u e)
  obtain ⟨s,e',g'⟩ := get ((mk_union_le E (X ∩ slab j)).trans_lt
    (add_lt_of_lt aleph0_lt_boundingNumber.le l (small j b)))
  obtain ⟨k,c,d'⟩ := cover s (u e')
  rcases lt_trichotomy j k with o | o | o
  · exact ⟨j,b,step e g b d,
      s,e',fun y h => (before j b k c o y h).trans_le (ge k c s d')⟩
  · subst k
    exact (g' (Or.inr ⟨e',d'⟩)).elim
  have z' := step e' (fun r => g' (Or.inl r)) c d'
  exact ⟨k,c,z',
    t,e,fun y h => (before k c j b o y h).trans_le (ge j b t d)⟩

theorem successor_bracket (P : Planks Y κ) {X : Set SIndex} (u : X ⊆ Y)
    (h : boundingNumber ≤ #X)
    (small : ∀ i ∈ P.roots, #↥(X ∩ P.slab i) < boundingNumber) :
    ∃ j ∈ P.roots, (X ∩ Iio j).Infinite ∧ ∃ t ∈ X, ∀ y ∈ P.slab j, y < t := by
  obtain ⟨z,m,w,r⟩ := initial_sample h
  obtain ⟨j,b,l,t⟩ := plank_after_segment P.ge P.cover P.before u h small m r
  exact ⟨j,b,w.mono (inter_subset_inter_right _ (Iio_subset_Iio l.le)),t⟩

end InfinitaryCombinatorics.MADTheory.ShelahPlate
