import InfinitaryCombinatorics.PCF.SquareScale
import InfinitaryCombinatorics.MAD.Square

/-! Approachability, ordinary stationary reflection and two-cardinal
reflection have different consequences for scales. -/
namespace InfinitaryCombinatorics
open Set Cardinal Ordinal
universe u

def Reflects (X : Type u) [LinearOrder X] : Prop :=
  ∀ S : Set X, Stationary S → ¬ Nonreflecting S

theorem Reflects.not_jensenSquare {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ)
    (h : Reflects (Order.succ κ).ord.ToType) : ¬ JensenSquare κ := by
  intro hs
  obtain ⟨T,ht,hn,_⟩ := hs.ladder_mad hk
  exact h T ht hn

namespace PCF
variable {X I : Type u} [LinearOrder X] [WellFoundedLT X] [LinearOrder I]
variable {a : I → Cardinal.{u}} {κ θ : Cardinal.{u}}

/-- Every initial segment of the cofinal sequence has an earlier code. -/
def Approachable (A : X → Set X) (δ : X) : Prop :=
  ∃ c : Set X, c ⊆ Iio δ ∧ δ ∈ PcfProject.StrictLimitPoints c ∧
    typeLT c = (Order.cof (Iio δ)).ord ∧ ∀ y < δ, ∃ t < δ, A t = c ∩ Iio y

def Approachability (X : Type u) [LinearOrder X] [WellFoundedLT X] : Prop :=
  ∃ A : X → Set X, (∀ x, BddAbove (A x)) ∧ ∃ D, IsClub D ∧ ∀ δ ∈ D, Approachable A δ

/-- A fixed sequence of codes works on a club of points: only the
individual point there needs to be approachable. -/
theorem TailScale.club_good_of_approachable [Nonempty X] [NoMaxOrder X]
    (F : TailScale a X) (ha : Factors a κ) (hk : ℵ₀ ≤ κ) (hcf : κ < Order.cof X)
    (hi : ∀ x : X, #(Iio x) ≤ κ) (A : X → Set X) :
    ∃ E : Set X, IsClub E ∧ ∀ δ ∈ E, Approachable A δ →
      #I < Order.cof (Iio δ) → GoodAt F.seq δ := by
  have step (x : X) : ∃ t : X, #(A x) < κ → ∃ z < t, BoundsAt F.seq (A x) z := by
    by_cases h : #(A x) < κ
    · obtain ⟨z,hz⟩ := F.uniform_bound ha h
      obtain ⟨t,ht⟩ := exists_gt z
      exact ⟨t,fun _ => ⟨z,ht,hz⟩⟩
    · exact ⟨x,fun h' => (h h').elim⟩
  choose t ht using step
  have hsmall : PcfProject.SmallInitialSegments (alpha := X) := by
    intro x
    obtain ⟨y,hy⟩ := exists_gt x
    exact Cardinal.lift_lt.mpr (((mk_le_mk_of_subset (show Iic x ⊆ Iio y from
      fun _ h => lt_of_le_of_lt h hy)).trans (hi y)).trans_lt hcf)
  have hn := (hk.trans_lt hcf).ne'
  have he := PcfProject.diagonalClubHypothesis_of_small_initial_segments hn hsmall
    (fun x => Ici (t x)) (fun _ => PcfProject.isClub_Ici _)
  refine ⟨_,he,fun δ hδ hA h => ?_⟩
  obtain ⟨c,_,hc,ho,hcode⟩ := hA
  have hle : typeLT c ≤ κ.ord :=
    ho.trans_le (ord_le_ord.mpr ((Order.cof_le_cardinalMk _).trans (hi δ)))
  apply F.good_of_cofinal_bounds hc h
  intro y hy
  obtain ⟨x,hx,hcode'⟩ := hcode y hy
  rw [← hcode']
  obtain ⟨z,hz,hb⟩ := ht x (by rw [hcode']; exact short_cut hc hle hy)
  exact ⟨z,hz.trans_le (hδ x hx),hb⟩

theorem TailScale.good_of_approachability [Nonempty X] [NoMaxOrder X]
    (F : TailScale a X) (ha : Factors a κ) (hk : ℵ₀ ≤ κ) (hcf : κ < Order.cof X)
    (hi : ∀ x : X, #(Iio x) ≤ κ) (hap : Approachability X) : GoodScale F.seq := by
  obtain ⟨A,_,D,hd,hD⟩ := hap
  obtain ⟨E,he,hE⟩ := F.club_good_of_approachable ha hk hcf hi A
  exact ⟨_,he.inter (hk.trans_lt hcf).ne' hd,fun δ hδ => hE δ hδ.1 (hD δ hδ.2)⟩

/-- A two-cardinal reflection principle for algebras. Every family of
coordinate operations and one extra operation has a closed suborder
of type θ meeting the distinguished κ-set in fewer than θ points. -/
def OrderedTransfer (X I : Type u) [LinearOrder X] [WellFoundedLT X]
    (κ θ : Cardinal.{u}) : Prop :=
  ∀ e : Point κ ↪ X, ∀ v : I → X → X, ∀ u : X → X,
    ∃ A : Set X, typeLT A = θ.ord ∧ #(A ∩ range e : Set X) < θ ∧
      (∀ x ∈ A, u x ∈ A) ∧ ∀ i, ∀ x ∈ A, v i x ∈ A

/-- Reflect coordinate evaluations and the operation taking the next
club point. Goodness at the supremum would inject a cofinal set into
the small distinguished part of the reflected structure. -/
theorem TailScale.stationary_bad_of_transfer [Nonempty X] [NoMaxOrder X]
    (F : TailScale a X) (ha : ∀ i, a i ≤ κ) (hx : κ ≤ #X)
    (hr : θ.IsRegular) (hi : #I < θ) (hcf : θ < Order.cof X)
    (h : OrderedTransfer X I κ θ) :
    Stationary {δ : X | Order.cof (Iio δ) = θ ∧ BadAt F.seq δ} := by
  classical
  letI := WellFoundedLT.toOrderBot X
  letI := WellFoundedLT.conditionallyCompleteLinearOrderBot X
  obtain ⟨e⟩ : Nonempty (Point κ ↪ X) := (mk_ord_toType κ).le.trans hx
  have hp (i : I) : Nonempty (Point (a i) ↪ Point κ) :=
    (mk_ord_toType _).le.trans ((ha i).trans (mk_ord_toType _).ge)
  let p := fun i => (hp i).some
  intro D hd
  have step (x : X) : ∃ y ∈ D, x < y := by
    obtain ⟨t,ht⟩ := exists_gt x
    obtain ⟨y,hy,h⟩ := hd.isCofinal t
    exact ⟨y,hy,ht.trans_le h⟩
  choose u hu hu' using step
  obtain ⟨A,ho,hsmall,hclosed,hv⟩ := h e (fun i x => e (p i (F.seq x i))) u
  have hA : #A = θ := by simpa using congrArg Ordinal.card ho
  have hc : Order.cof A = θ := by rw [← Ordinal.cof_type,ho,hr.cof_ord]
  have hbdd : BddAbove A := BddAbove.of_not_isCofinal fun hco =>
    hcf.not_ge ((Order.cof_le hco).trans hA.le)
  have hne : A.Nonempty := Set.nonempty_coe_sort.mp
    (mk_ne_zero_iff.mp (hA.trans_ne (aleph0_pos.trans_le hr.aleph0_le).ne'))
  let δ := sSup A
  have hlt (x) (hx : x ∈ A) : x < δ :=
    (hu' x).trans_le (le_csSup hbdd (hclosed x hx))
  have co (x : Iio δ) : ∃ y ∈ A, x.val < y := (lt_csSup_iff hbdd hne).mp x.property
  choose b hb hb' using co
  let d : A → Iio δ := fun x => ⟨x.val,hlt _ x.property⟩
  have hmono : StrictMono d := fun _ _ h => h
  have hco : IsCofinal (range d) :=
    fun x => ⟨_,mem_range_self (f := d) ⟨b x,hb x⟩,(hb' x).le⟩
  have heq := (Order.cof_congr_of_strictMono hmono hco).symm.trans hc
  have hδ := hi.trans_eq heq.symm
  refine ⟨δ,⟨heq,hδ,?_⟩,?_⟩
  · intro hg
    letI : NoMaxOrder (Iio δ) := ⟨fun x => ⟨⟨b x,hlt _ (hb x)⟩,hb' x⟩⟩
    have hg' : Good (fun x => F.seq (b x)) :=
      Good.transfer hg hδ (fun x => ⟨x,le_rfl,F.increasing (hb' x)⟩)
        (fun x => ⟨⟨u (b x),hlt _ (hclosed _ (hb x))⟩,F.increasing (hu' _)⟩)
        (fun _ _ h => F.increasing h)
    obtain ⟨S,hs,i,hi'⟩ := hg'
    have hm : StrictMono (fun x : S => F.seq (b x.val) i) :=
      fun x y h => hi' _ x.property _ y.property h i le_rfl
    have hle : #S ≤ #(A ∩ range e : Set X) :=
      ⟨⟨fun x => ⟨_,hv i _ (hb x.val),mem_range_self _⟩,
        fun _ _ he => hm.injective ((p i).injective (e.injective (congrArg Subtype.val he)))⟩⟩
    exact hsmall.not_ge (heq.ge.trans ((Order.cof_le hs).trans hle))
  · apply PcfProject.strictLimitPoints_subset_of_dirSupClosed hd.dirSupClosed
    obtain ⟨x,hx⟩ := hne
    refine ⟨⟨x,hlt x hx⟩,fun y hy => ?_⟩
    let t : Iio δ := ⟨y,hy⟩
    exact ⟨u (b t),hu _,(hb' t).trans (hu' _),hlt _ (hclosed _ (hb t))⟩

theorem TailScale.bad_of_transfer [Nonempty X] [NoMaxOrder X]
    (F : TailScale a X) (ha : ∀ i, a i ≤ κ) (hx : κ ≤ #X)
    (hr : θ.IsRegular) (hi : #I < θ) (hcf : θ < Order.cof X)
    (h : OrderedTransfer X I κ θ) : BadScale F.seq := by
  rw [bad_iff_stationary]
  intro D hd
  obtain ⟨δ,hδ,hm⟩ := F.stationary_bad_of_transfer ha hx hr hi hcf h D hd
  exact ⟨δ,hδ.2,hm⟩

omit [WellFoundedLT X] in
/-- A single coordinate beyond the common threshold already has
room for a cofinal set. -/
theorem Good.cof_bound {f : X → Section a} (h : Good f) :
    ∃ i, ∀ j ≥ i, Order.cof X ≤ a j := by
  obtain ⟨S,hs,i,hi⟩ := h
  refine ⟨i,fun j hj => (Order.cof_le hs).trans ?_⟩
  have hm : StrictMono (fun x : S => f x.val j) :=
    fun x y h => hi _ x.property _ y.property h j hj
  exact (mk_le_of_injective hm.injective).trans (mk_ord_toType _).le

omit [WellFoundedLT X] in
theorem badAt_of_small_factors {f : X → Section a} {δ : X}
    (h : #I < Order.cof (Iio δ)) (hs : ∀ i, ∃ j ≥ i, a j < Order.cof (Iio δ)) :
    BadAt f δ := by
  refine ⟨h,fun hg => ?_⟩
  obtain ⟨i,hi⟩ := Good.cof_bound hg
  obtain ⟨j,hj,hlt⟩ := hs i
  exact hlt.not_ge (hi j hj)

end PCF
end InfinitaryCombinatorics
