import InfinitaryCombinatorics.PCF.ScalePoints
import InfinitaryCombinatorics.Principles.SquareTree

/-! Weak square excludes bad scales. The proof bounds all short traces at
each level, takes a diagonal club of closure points and thins the intervals
on an individual club. No restriction to countable cofinality is used. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set Ordinal
universe u
variable {I X : Type u} [LinearOrder I] [LinearOrder X]
variable {a : I → Cardinal.{u}} {κ : Cardinal.{u}}

/-- The factors are regular and eventually above every fixed smaller size. -/
structure Factors (a : I → Cardinal.{u}) (κ : Cardinal.{u}) : Prop where
  regular : ∀ i, (a i).IsRegular
  below : ∀ i, a i < κ
  tend : ∀ μ < κ, ∃ i, ∀ j ≥ i, μ < a j

def BoundsAt (f : X → Section a) (s : Set X) (z : X) :=
  ∃ i, ∀ j ≥ i, ∀ x ∈ s, f x j < f z j

theorem TailScale.uniform_bound (F : TailScale a X) (ha : Factors a κ)
    {s : Set X} (hs : #s < κ) : ∃ z, BoundsAt F.seq s z := by
  classical
  obtain ⟨i,hi⟩ := ha.tend _ hs
  have hb (j : I) : ∃ b : Point (a j), i ≤ j → ∀ x ∈ s, F.seq x j < b := by
    by_cases h : i ≤ j
    · obtain ⟨b,hb⟩ := strict_bound (ha.regular j) (hi j h) (fun x : s => F.seq x.val j)
      exact ⟨b,fun _ x hx => hb ⟨x,hx⟩⟩
    · obtain ⟨b⟩ : Nonempty (Point (a j)) := mk_ne_zero_iff.mp (by
        rw [Point,mk_ord_toType]
        exact (aleph0_pos.trans_le (ha.regular j).aleph0_le).ne')
      exact ⟨b,fun h' => (h h').elim⟩
  choose b hb' using hb
  obtain ⟨z,k,hk⟩ := F.cofinal b
  refine ⟨z,max i k,fun j hj x hx => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hj
  exact (hb' j h1 x hx).trans (hk j h2)

theorem BoundsAt.later {f : X → Section a} {s : Set X} {x y} (h : BoundsAt f s x)
    (hf : Increasing f) (hxy : x < y) : BoundsAt f s y := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨k,hk⟩ := hf hxy
  exact ⟨max i k,fun j hj t ht =>
    (hi j (max_le_iff.mp hj).1 t ht).trans (hk j (max_le_iff.mp hj).2)⟩

theorem TailScale.good_of_cofinal_bounds (F : TailScale a X) {δ : X} {c : Set X}
    (hc : δ ∈ PcfProject.StrictLimitPoints c) (hcf : #I < Order.cof (Iio δ))
    (h : ∀ y < δ, ∃ z < δ, BoundsAt F.seq (c ∩ Iio y) z) : GoodAt F.seq δ := by
  let S := {x : Iio δ | x.val ∈ c}
  have hs : IsCofinal S := by
    intro x
    obtain ⟨y,hy,h1,h2⟩ := hc.2 _ x.property
    exact ⟨⟨y,h2⟩,hy,h1.le⟩
  letI : NoMaxOrder (Iio δ) := ⟨fun x => by
    obtain ⟨y,_,h1,h2⟩ := hc.2 _ x.property
    exact ⟨⟨y,h2⟩,h1⟩⟩
  let P (x y : Iio δ) (i : I) := y ∈ S ∧ ∀ j ≥ i, ∀ t ∈ c ∩ Iio x.val, F.seq t j < F.seq y.val j
  apply sandwich hcf hs P
  · intro x _
    obtain ⟨z,hz,hb⟩ := h x.val x.property
    obtain ⟨y,hy,h1,h2⟩ := hc.2 (max x.val z) (max_lt x.property hz)
    obtain ⟨i,hi⟩ := hb.later F.increasing ((le_max_right _ _).trans_lt h1)
    exact ⟨⟨y,h2⟩,(le_max_left x.val z).trans h1.le,i,hy,hi⟩
  · intro i
    refine ⟨i,fun _ y => y,?_,?_⟩
    · intro x hx y h
      refine ⟨le_of_not_gt fun hlt => ?_,le_rfl⟩
      exact lt_irrefl _ (h.2 i le_rfl y.val ⟨h.1,hlt⟩)
    · intro x _ y h x' _ y' h' hy j hj
      exact h'.2 j hj y.val ⟨h.1,hy⟩

variable [WellFoundedLT X]

theorem short_cut {c : Set X} {δ x : X} (hc : δ ∈ PcfProject.StrictLimitPoints c)
    (ht : typeLT c ≤ κ.ord) (hx : x < δ) : #(c ∩ Iio x : Set X) < κ := by
  obtain ⟨y,hy,hxy,_⟩ := hc.2 x hx
  let z : c := ⟨y,hy⟩
  have hlt : #(Iio z) < κ := lt_ord.mp ((typein_lt_type LT.lt z).trans_le ht)
  apply lt_of_le_of_lt _ hlt
  exact ⟨⟨fun t => ⟨⟨t.val,t.property.1⟩,lt_trans t.property.2 hxy⟩,
    fun _ _ he => Subtype.ext (congrArg (fun t : Iio z => t.val.val) he)⟩⟩

theorem TailScale.good_of_thin [Nonempty X] [NoMaxOrder X] (F : TailScale a X)
    (ha : Factors a κ) (hk : ℵ₀ ≤ κ) (hcf : κ < Order.cof X)
    (hi : PcfProject.SmallInitialSegments (alpha := X))
    {C : X → Set X} (hc : ∀ x ∈ PcfProject.StrictLimitPoints univ,
      ClubBelow (C x) x ∧ typeLT (C x) ≤ κ.ord) (hw : ∀ x, #(ClubCuts C x) ≤ κ) :
    GoodScale F.seq := by
  let A (x) := {s ∈ ClubCuts C x | #s < κ}
  have step (x) : ∃ t : X, ∀ s ∈ A x, ∃ z < t, BoundsAt F.seq s z := by
    choose z hz using fun s : A x => F.uniform_bound ha s.property.2
    have hn : ¬ IsCofinal (range z) := fun h => hcf.not_ge
      ((Order.cof_le h).trans (mk_range_le.trans ((mk_le_mk_of_subset
        (show A x ⊆ ClubCuts C x from fun _ h => h.1)).trans (hw x))))
    unfold IsCofinal at hn
    push Not at hn
    obtain ⟨t,ht⟩ := hn
    exact ⟨t,fun s hs => ⟨_,ht _ (mem_range_self (f := z) ⟨s,hs⟩),hz ⟨s,hs⟩⟩⟩
  choose t ht using step
  have hn := (hk.trans_lt hcf).ne'
  have hd := PcfProject.diagonalClubHypothesis_of_small_initial_segments hn hi
    (fun x => Ici (t x)) (fun _ => PcfProject.isClub_Ici _)
  have hl := PcfProject.strictLimitPoints_isClub hn
    (show IsCofinal (univ : Set X) from fun x => ⟨x,mem_univ _,le_rfl⟩)
  refine ⟨_,hd.inter hn hl,fun δ hδ h => F.good_of_cofinal_bounds (hc δ hδ.2).1.2.1 h ?_⟩
  intro y hy
  have hm : C δ ∩ Iio y ∈ A y :=
    ⟨⟨δ,hδ.2,hy.le,rfl⟩,short_cut (hc δ hδ.2).1.2.1 (hc δ hδ.2).2 hy⟩
  obtain ⟨z,hz,hb⟩ := ht y _ hm
  exact ⟨z,hz.trans_le (hδ.1 y hy),hb⟩

theorem TailScale.good_of_weakSquare (F : TailScale a (Point (Order.succ κ)))
    (ha : Factors a κ) (hk : ℵ₀ ≤ κ) (hw : WeakSquare κ) : GoodScale F.seq := by
  obtain ⟨C,hc,_,ht⟩ := (weakSquare_iff_cuts hk).mp hw
  letI := Cardinal.noMaxOrder (hk.trans (Order.lt_succ κ).le)
  letI : Nonempty (Order.succ κ).ord.ToType := mk_ne_zero_iff.mp (by
    rw [mk_ord_toType]; exact (aleph0_pos.trans_le (hk.trans (Order.lt_succ _).le)).ne')
  have hcf : κ < Order.cof (Order.succ κ).ord.ToType := by
    rw [cof_toType,(isRegular_succ hk).cof_ord]
    exact Order.lt_succ _
  exact F.good_of_thin ha hk hcf
    (PcfProject.smallInitialSegments_ord_toType_of_isRegular (isRegular_succ hk)) hc ht

theorem TailScale.bad_not_weakSquare (F : TailScale a (Point (Order.succ κ)))
    (ha : Factors a κ) (hk : ℵ₀ ≤ κ) (h : BadScale F.seq) : ¬ WeakSquare κ :=
  fun hw => h (F.good_of_weakSquare ha hk hw)

end InfinitaryCombinatorics.PCF
