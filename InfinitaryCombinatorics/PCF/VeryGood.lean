import InfinitaryCombinatorics.PCF.SquareScale
import InfinitaryCombinatorics.PCF.ScaleTransfer
import InfinitaryCombinatorics.Principles.SquareReflection
import Mathlib.Data.Finset.Max

/-! A scale tailored to a coherent sequence. At stage y, coordinate j
dominates every earlier value indexed by C y as soon as that row is
smaller than a j. This gives a single tail on a club below each eligible
limit, while the original scale is used only to bound arbitrary prefixes. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set Ordinal
universe u
variable {X I : Type u} [LinearOrder X] [LinearOrder I]
variable {a : I → Cardinal.{u}} {κ : Cardinal.{u}}

def VeryGoodAt (f : X → Section a) (δ : X) : Prop :=
  ∃ S : Set (Iio δ), IsClub S ∧ ∃ i, ∀ x ∈ S, ∀ y ∈ S, x < y →
    ∀ j ≥ i, f x.val j < f y.val j

def VeryGoodScale (f : X → Section a) : Prop :=
  ∃ D : Set X, IsClub D ∧ ∀ δ ∈ D, #I < Order.cof (Iio δ) → VeryGoodAt f δ

theorem VeryGoodAt.good {f : X → Section a} {δ : X} (h : VeryGoodAt f δ) :
    GoodAt f δ := by
  obtain ⟨S,hs,ht⟩ := h
  exact ⟨S,hs.isCofinal,ht⟩

theorem VeryGoodScale.good {f : X → Section a} (h : VeryGoodScale f) : GoodScale f := by
  obtain ⟨D,hd,hv⟩ := h
  exact ⟨D,hd,fun δ hm hcf => (hv δ hm hcf).good⟩

theorem Factors.large_index (ha : Factors a κ) (hk : ℵ₀ ≤ κ) : ℵ₀ ≤ #I := by
  classical
  by_contra! h
  letI : Finite I := lt_aleph0_iff_finite.mp h
  letI := Fintype.ofFinite I
  obtain ⟨i,_⟩ := ha.tend 0 (aleph0_pos.trans_le hk)
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image Finset.univ a ⟨i,Finset.mem_univ _⟩
  obtain ⟨j,hj⟩ := ha.tend _ (ha.below m)
  exact (hj j le_rfl).not_ge (hm j (Finset.mem_univ _))

/-- Simultaneous control of every coordinate where the designated row fits. -/
def Follows (C : X → Set X) (f : X → Section a) : Prop :=
  ∀ y x, x < y → x ∈ C y → ∀ j, #(C y) < a j → f x j < f y j

theorem TailScale.prefix_bound (F : TailScale a X)
    (hi : PcfProject.SmallInitialSegments (alpha := X))
    (y : X) (v : ∀ x, x < y → Section a) :
    ∃ b, ∀ x h, TailLT (v x h) (F.seq b) := by
  choose z hz using fun x : Iio y => F.cofinal (v x.val x.property)
  have small : #(Iic y) < Order.cof X := Cardinal.lift_lt.mp (hi y)
  have hn : ¬ IsCofinal (range z) := fun h => small.not_ge
    ((Order.cof_le h).trans (mk_range_le.trans (mk_le_mk_of_subset Iio_subset_Iic_self)))
  unfold IsCofinal at hn
  push Not at hn
  obtain ⟨b,hb⟩ := hn
  exact ⟨b,fun x hx => (hz ⟨x,hx⟩).trans (F.increasing (hb _ (mem_range_self _)))⟩

variable [WellFoundedLT X]

/-- Rows may vary with both the stage and the coordinate. Only rows
strictly smaller than the current regular factor are charged. -/
theorem TailScale.follow_rows (F : TailScale a X) [NoMaxOrder X]
    (ha : ∀ j, (a j).IsRegular) (hi : PcfProject.SmallInitialSegments (alpha := X))
    (C : X → I → Set X) :
    ∃ G : TailScale a X, (∀ y, TailLT (F.seq y) (G.seq y)) ∧
      ∀ y x, x < y → ∀ j, x ∈ C y j → #(C y j) < a j → G.seq x j < G.seq y j := by
  classical
  have step (y : X) (v : ∀ x, x < y → Section a) :
      ∃ g : Section a, TailLT (F.seq y) g ∧ (∀ x h, TailLT (v x h) g) ∧
        ∀ x (h : x < y), ∀ j, x ∈ C y j → #(C y j) < a j → v x h j < g j := by
    obtain ⟨b,hb⟩ := F.prefix_bound hi y v
    obtain ⟨z,hz⟩ := exists_gt (max y b)
    obtain ⟨hy,hbz⟩ := max_lt_iff.mp hz
    have bound (j : I) : ∃ t : Point (a j), F.seq z j ≤ t ∧
        ∀ x (h : x < y), x ∈ C y j → #(C y j) < a j → v x h j < t := by
      by_cases hs : #(C y j) < a j
      · let d (x : C y j) := if h : x.val < y then v x.val h j else F.seq z j
        obtain ⟨u,hu⟩ := strict_bound (ha j) hs d
        refine ⟨max (F.seq z j) u,le_max_left _ _,fun x h hx _ => ?_⟩
        have hlt : v x h j < u := by simpa only [d,dif_pos h] using hu ⟨x,hx⟩
        exact hlt.trans_le (le_max_right _ _)
      · exact ⟨_,le_rfl,fun _ _ _ h => (hs h).elim⟩
    choose g hg using bound
    have pass {f : Section a} (h : TailLT f (F.seq z)) : TailLT f g := by
      obtain ⟨i,hi'⟩ := h
      exact ⟨i,fun j hj => (hi' j hj).trans_le (hg j).1⟩
    exact ⟨g,pass (F.increasing hy),fun x h => pass ((hb x h).trans (F.increasing hbz)),
      fun x h j hx => (hg j).2 x h hx⟩
  let f : X → Section a := WellFounded.fix wellFounded_lt (fun y v => (step y v).choose)
  have eq (y) : f y = (step y (fun x _ => f x)).choose := WellFounded.fix_eq _ _ _
  have rule (y) : TailLT (F.seq y) (f y) ∧ (∀ x < y, TailLT (f x) (f y)) ∧
      ∀ x, x < y → ∀ j, x ∈ C y j → #(C y j) < a j → f x j < f y j := by
    rw [eq y]
    exact (step y (fun x _ => f x)).choose_spec
  have cf (g) : ∃ y, TailLT g (f y) := by
    obtain ⟨y,hy⟩ := F.cofinal g
    exact ⟨y,hy.trans (rule y).1⟩
  exact ⟨⟨f,fun {_ y} h => (rule y).2.1 _ h,cf⟩,fun y => (rule y).1,fun y => (rule y).2.2⟩

theorem TailScale.follow (F : TailScale a X) [NoMaxOrder X]
    (ha : ∀ j, (a j).IsRegular) (hi : PcfProject.SmallInitialSegments (alpha := X))
    (C : X → Set X) :
    ∃ G : TailScale a X, (∀ y, TailLT (F.seq y) (G.seq y)) ∧ Follows C G.seq := by
  obtain ⟨G,hg,h⟩ := F.follow_rows ha hi (fun y _ => C y)
  exact ⟨G,hg,fun y x hxy hx j => h y x hxy j hx⟩

/-- Each cut has a tail threshold. A cofinal fiber of thresholds controls
all smaller cuts, even when the order type bound is attained. -/
theorem veryGoodAt_of_cuts {c : Set X} {f : X → Section a} {δ : X} {μ : Cardinal.{u}}
    (ha : Factors a κ) (hk : ℵ₀ ≤ κ) (hμ : μ < κ)
    (hrow : ClubBelow c δ) (ht : typeLT c ≤ κ.ord)
    (hf : ∀ y < δ, y ∈ PcfProject.StrictLimitPoints c →
      ∀ x ∈ c, x < y → ∀ j, μ < a j → #(c ∩ Iio y : Set X) < a j → f x j < f y j)
    (hcf : #I < Order.cof (Iio δ)) : VeryGoodAt f δ := by
  obtain ⟨a₀,h₀⟩ := hrow.2.1.1
  letI : Nonempty (Iio δ) := ⟨⟨a₀,h₀⟩⟩
  letI : NoMaxOrder (Iio δ) := ⟨fun x => by
    obtain ⟨y,_,h1,h2⟩ := hrow.2.1.2 _ x.property
    exact ⟨⟨y,h2⟩,h1⟩⟩
  obtain ⟨i₀,hi₀⟩ := ha.tend μ hμ
  have hu : IsCofinal {x : Iio δ | x.val ∈ c} := by
    intro x
    obtain ⟨y,hy,h1,h2⟩ := hrow.2.1.2 _ x.property
    exact ⟨⟨y,h2⟩,hy,h1.le⟩
  let A (i : I) := {x : Iio δ | ∀ j ≥ i, #(c ∩ Iio x.val : Set X) < a j}
  have cover : IsCofinal (⋃ i, A i) := by
    intro x
    obtain ⟨i,hi⟩ := ha.tend _ (short_cut hrow.2.1 ht x.property)
    exact ⟨x,mem_iUnion.mpr ⟨i,hi⟩,le_rfl⟩
  obtain ⟨i,hi⟩ := isCofinal_of_isCofinal_iUnion cover hcf
  refine ⟨_,PcfProject.strictLimitPoints_isClub ((ha.large_index hk).trans_lt hcf).ne' hu,
    max i i₀,fun x hx y hy hxy j hj => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hj
  apply hf _ y.property (acc_below hy) x.val (hrow.2.2 x.val x.property (acc_below hx))
    hxy j (hi₀ j h₂)
  obtain ⟨z,hz,hyz⟩ := hi y
  exact lt_of_le_of_lt (mk_le_mk_of_subset (inter_subset_inter_right _ (Iio_subset_Iio hyz)))
    (hz j h₁)

theorem Follows.veryGoodAt {C : X → Set X} {f : X → Section a} (hf : Follows C f)
    (ha : Factors a κ) (hk : ℵ₀ ≤ κ) (hc : CoherentClubs C)
    {δ : X} (hd : δ ∈ PcfProject.StrictLimitPoints univ) (ht : typeLT (C δ) ≤ κ.ord)
    (hcf : #I < Order.cof (Iio δ)) : VeryGoodAt f δ := by
  apply veryGoodAt_of_cuts ha hk (aleph0_pos.trans_le hk) (hc.1 δ hd) ht _ hcf
  intro y hy hcy x hx hxy j _ hs
  apply hf y x hxy _ j
  · rwa [hc.2 δ hd y hy hcy]
  · rw [hc.2 δ hd y hy hcy]
    exact ⟨hx,hxy⟩

theorem TailScale.veryGood_of_square (F : TailScale a (Point (Order.succ κ)))
    (ha : Factors a κ) (hk : ℵ₀ ≤ κ) (hs : JensenSquare κ) :
    ∃ G : TailScale a (Point (Order.succ κ)), (∀ y, TailLT (F.seq y) (G.seq y)) ∧
      VeryGoodScale G.seq := by
  obtain ⟨C,hc,ht⟩ := hs
  letI := Cardinal.noMaxOrder (hk.trans (Order.lt_succ κ).le)
  letI : Nonempty (Order.succ κ).ord.ToType := mk_ne_zero_iff.mp (by
    rw [mk_ord_toType]; exact (aleph0_pos.trans_le (hk.trans (Order.lt_succ _).le)).ne')
  obtain ⟨G,hg,hf⟩ := F.follow ha.regular
    (PcfProject.smallInitialSegments_ord_toType_of_isRegular (isRegular_succ hk)) C
  have hcf : ℵ₀ < Order.cof (Order.succ κ).ord.ToType := by
    rw [cof_toType,(isRegular_succ hk).cof_ord]
    exact hk.trans_lt (Order.lt_succ _)
  exact ⟨G,hg,_,PcfProject.strictLimitPoints_isClub hcf.ne'
    (show IsCofinal (univ : Set (Point (Order.succ κ))) from fun x => ⟨x,mem_univ _,le_rfl⟩),
    fun δ hd => hf.veryGoodAt ha hk hc hd (ht δ hd)⟩

end InfinitaryCombinatorics.PCF
