import InfinitaryCombinatorics.PCF.ApproachIdeal

/-!
# Coherence by record codes of bounded prefixes

The successor part of the construction for Shelah, Sh:420, Claim 1.3(1).
Code each distinct bounded row at a successor above all its members.
Along a cofinal sequence, take just the codes which establish a new
record. Everything below such a code can be decoded from that prefix,
irrespective of which cofinal sequence produced it.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] {κ : Cardinal.{u}}

/-- The code depends on the set itself, not on an index witnessing its appearance. -/
structure PrefixCode (A : X → Set X) where
  tag : Set X → X
  read : X → Set X
  decode : ∀ B ∈ range A, read (tag B) = B
  above : ∀ B ∈ range A, B ⊆ Iio (tag B)
  successor : ∀ B ∈ range A, ∃ v, v ⋖ tag B

theorem prefixCode_exists (hk : κ.IsRegular) {A : Point κ → Set (Point κ)}
    (ha : ∀ i, BddAbove (A i)) : Nonempty (PrefixCode A) := by
  letI := point_nonempty hk
  letI := Cardinal.noMaxOrder hk.aleph0_le
  have step (i : Point κ) (v : ∀ j, j < i → Point κ) :
      ∃ t, (∀ j (h : j < i), v j h < t) ∧ A i ⊆ Iio t ∧ ∃ b, b ⋖ t := by
    obtain ⟨d,hd⟩ := strict_bound hk (initial_small i) (fun j => v j.val j.property)
    obtain ⟨b,hb⟩ := ha i
    obtain ⟨t,ht,hm⟩ := wellFounded_lt.has_min (Ioi (max d b)) (exists_gt _)
    have h : max d b < t := ht
    exact ⟨t,fun j hj => (hd ⟨j,hj⟩).trans (max_lt_iff.mp h).1,
      fun _ hx => (hb hx).trans_lt (max_lt_iff.mp h).2,_,ht,fun {_} h' => hm _ h'⟩
  let e : Point κ → Point κ := WellFounded.fix wellFounded_lt (fun i v => (step i v).choose)
  have note (i) : (∀ j < i, e j < e i) ∧ A i ⊆ Iio (e i) ∧ ∃ b, b ⋖ e i := by
    have he : e i = (step i (fun j _ => e j)).choose := WellFounded.fix_eq _ _ _
    rw [he]
    exact (step i _).choose_spec
  have hm : StrictMono e := fun {_ i} h => (note i).1 _ h
  refine ⟨fun B => e (Function.invFun A B),fun x => A (Function.invFun e x),
    fun B h => ?_,fun B h => ?_,fun _ _ => (note _).2.2⟩
  · dsimp only
    rw [Function.leftInverse_invFun hm.injective]
    exact Function.invFun_eq h
  · have hb := (note (Function.invFun A B)).2.1
    rw [Function.invFun_eq h] at hb
    exact hb

variable {A : X → Set X} (p : PrefixCode A)

/-- A listed prefix whose code exceeds the code of every earlier prefix. -/
def PrefixCode.record (S : Set X) (x : X) : Prop :=
  x ∈ S ∧ S ∩ Iio x ∈ range A ∧
    ∀ y ∈ S, y < x → p.tag (S ∩ Iio y) < p.tag (S ∩ Iio x)

def PrefixCode.records (S : Set X) : Set X :=
  (fun x => p.tag (S ∩ Iio x)) '' {x | p.record S x}

theorem PrefixCode.record_cut {S : Set X} {x y : X} (h : y < x) :
    p.record (S ∩ Iio x) y ↔ p.record S y := by
  have eq {w : X} (hw : w < x) : S ∩ Iio x ∩ Iio w = S ∩ Iio w :=
    Set.ext fun t => ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,lt_trans e.2 hw⟩,e.2⟩⟩
  unfold PrefixCode.record
  rw [eq h]
  constructor
  · rintro ⟨hy,hm,ha⟩
    refine ⟨hy.1,hm,fun w hw hwy => ?_⟩
    have e := ha w ⟨hw,hwy.trans h⟩ hwy
    rwa [eq (hwy.trans h)] at e
  · rintro ⟨hy,hm,ha⟩
    refine ⟨⟨hy,h⟩,hm,fun w hw hwy => ?_⟩
    rw [eq (hwy.trans h)]
    exact ha _ hw.1 hwy

theorem PrefixCode.records_cut {S : Set X} {x : X} (hx : p.record S x) :
    p.records (S ∩ Iio x) = p.records S ∩ Iio (p.tag (S ∩ Iio x)) := by
  have eq {w : X} (hw : w < x) : S ∩ Iio x ∩ Iio w = S ∩ Iio w :=
    Set.ext fun t => ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,lt_trans e.2 hw⟩,e.2⟩⟩
  ext t
  constructor
  · rintro ⟨y,hy,rfl⟩
    have h : y < x := hy.1.2
    dsimp only
    rw [eq h]
    exact ⟨⟨y,(p.record_cut h).mp hy,rfl⟩,hx.2.2 _ hy.1.1 h⟩
  · rintro ⟨⟨y,hy,rfl⟩,h⟩
    have hlt : y < x := by
      rcases lt_trichotomy y x with a|rfl|a
      · exact a
      · exact (lt_irrefl _ h).elim
      exact (lt_asymm (hy.2.2 _ hx.1 a) h).elim
    exact ⟨y,(p.record_cut hlt).mpr hy,congrArg p.tag (eq hlt)⟩

/-- Order type cannot increase when passing to record codes. -/
theorem PrefixCode.records_type [WellFoundedLT X] (S : Set X) :
    typeLT (p.records S) ≤ typeLT S := by
  choose f hf he using fun t : p.records S => (show
    ∃ x, p.record S x ∧ p.tag (S ∩ Iio x) = t.val from t.property)
  let g : p.records S → S := fun t => ⟨f t,(hf t).1⟩
  have hm : StrictMono g := by
    intro x y h
    change f x < f y
    have h' : p.tag (S ∩ Iio (f x)) < p.tag (S ∩ Iio (f y)) := by
      rw [he x,he y]
      exact h
    rcases lt_trichotomy (f x) (f y) with hl|heq|hl
    · exact hl
    · rw [heq] at h'
      exact (lt_irrefl _ h').elim
    exact (lt_asymm h' ((hf x).2.2 _ (hf y).1 hl)).elim
  exact (RelEmbedding.ofMonotone (r := (· < ·)) (s := (· < ·)) g
    (fun _ _ h => hm h)).ordinal_type_le

/-- If every proper prefix is tagged below z, the records alone still
approach z: use the first tag strictly above a given bound. -/
theorem PrefixCode.records_cofinal [WellFoundedLT X] {S : Set X} {z : X}
    (hl : z ∈ StrictLimitPoints S)
    (h : ∀ x ∈ S, S ∩ Iio x ∈ range A ∧ p.tag (S ∩ Iio x) < z) :
    p.records S ⊆ Iio z ∧ z ∈ StrictLimitPoints (p.records S) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact (h x hx.1).2
  refine ⟨hl.1,fun y hy => ?_⟩
  obtain ⟨s,hs,hys,hsz⟩ := hl.2 y hy
  obtain ⟨t,ht,hst,_⟩ := hl.2 s hsz
  have ht' : s < p.tag (S ∩ Iio t) := p.above _ (h t ht).1 ⟨hs,hst⟩
  obtain ⟨x,⟨hx,hyx⟩,hm⟩ := wellFounded_lt.has_min
    {x | x ∈ S ∧ y < p.tag (S ∩ Iio x)} ⟨t,ht,hys.trans ht'⟩
  refine ⟨_,⟨x,⟨hx,(h x hx).1,fun w hw hwx => ?_⟩,rfl⟩,hyx,(h x hx).2⟩
  exact (le_of_not_gt (fun h' => hm w ⟨hw,h'⟩ hwx)).trans_lt hyx

/-- A cofinal row cannot be shorter than the initial ordinal of cofinality. -/
theorem row_type_lower [WellFoundedLT X] {S : Set X} {z : X} (hs : S ⊆ Iio z)
    (hl : z ∈ StrictLimitPoints S) : (Order.cof (Iio z)).ord ≤ typeLT S := by
  let f : S → Iio z := fun x => ⟨x.val,hs x.property⟩
  have h : IsCofinal (range f) := by
    intro y
    obtain ⟨x,hx,hy,_⟩ := hl.2 y.val y.property
    exact ⟨_,mem_range_self (⟨x,hx⟩ : S),hy.le⟩
  rw [Cardinal.ord_le,Ordinal.card_type]
  exact (Order.cof_le h).trans mk_range_le

/-- Unclosed coherent rows. Every entry, not just every limit point,
determines the whole earlier row. -/
def SuccessorRows (R : X → Set X) : Prop :=
  (∀ z, R z ⊆ Iio z) ∧ ∀ z, ∀ x ∈ R z, (∃ v, v ⋖ x) ∧ R x = R z ∩ Iio x

/-- Uniform construction for a fixed list. On one club the same system
works at *every* approachable point for that list. -/
theorem successorRows_of_list (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    {L : Point κ → Set (Point κ)} (hL : ∀ i, BddAbove (L i)) :
    ∃ R, SuccessorRows R ∧ ∃ D, IsClub D ∧ ∀ z ∈ D, Approachable L z →
      z ∈ StrictLimitPoints (R z) ∧ typeLT (R z) = (Order.cof (Iio z)).ord := by
  classical
  letI := point_nonempty hk
  letI := Cardinal.noMaxOrder hk.aleph0_le
  obtain ⟨q⟩ := prefixCode_exists hk hL
  choose! T hsub hlim hot ht using fun z (h : Approachable L z) => h
  let B (z : Point κ) := if ∃ v, v ⋖ z then q.read z else T z
  let R (z : Point κ) := q.records (B z) ∩ Iio z
  have hr : SuccessorRows R := by
    refine ⟨fun _ _ hx => hx.2,?_⟩
    rintro z _ ⟨⟨x,hx,rfl⟩,hlt⟩
    have hn := q.successor _ hx.2.1
    refine ⟨hn,?_⟩
    let t := q.tag (B z ∩ Iio x)
    have eq : B t = B z ∩ Iio x := (if_pos hn).trans (q.decode _ hx.2.1)
    change q.records (B t) ∩ Iio t = q.records (B z) ∩ Iio z ∩ Iio t
    rw [eq,q.records_cut hx]
    exact Set.ext fun w => ⟨fun h => ⟨⟨h.1.1,Iio_subset_Iio (show t < z from hlt).le h.2⟩,h.2⟩,fun h =>
      ⟨⟨h.1.1,h.2⟩,h.2⟩⟩
  have hn := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hk hu
  have diag := diagonalClubHypothesis_of_small_initial_segments hn
    (smallInitialSegments_ord_toType_of_isRegular hk)
  choose up hup using fun t : Point κ => exists_gt (q.tag (L t))
  refine ⟨R,hr,_,diag (fun t => Ici (up t)) (fun _ => PcfProject.isClub_Ici _),fun z hz h => ?_⟩
  have hns : ¬ ∃ v, v ⋖ z := by
    rintro ⟨v,hv⟩
    obtain ⟨_,_,hy,hyz⟩ := (hlim z h).2 _ hv.1
    exact hv.2 hy hyz
  have hb : B z = T z := if_neg hns
  have tagged (x) (hx : x ∈ T z) :
      T z ∩ Iio x ∈ range L ∧ q.tag (T z ∩ Iio x) < z := by
    obtain ⟨t,htz,he⟩ := ht z h x (hsub z h hx)
    exact ⟨⟨t,he⟩,by rw [← he]; exact (hup t).trans_le (hz t htz)⟩
  obtain ⟨hcut,hco⟩ := q.records_cofinal (hlim z h) tagged
  have eq : R z = q.records (T z) := by
    unfold R
    rw [hb,inter_eq_self_of_subset_left hcut]
  rw [eq]
  exact ⟨hco,le_antisymm ((q.records_type _).trans_eq (hot z h)) (row_type_lower hcut hco)⟩

end InfinitaryCombinatorics.PCF
