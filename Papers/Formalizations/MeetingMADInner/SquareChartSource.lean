import Formalizations.MeetingMADInner.CoherentReaders
import InfinitaryCombinatorics.PCF.Singular
import InfinitaryCombinatorics.Invariants.Cofinality

/-! # The weak-square chart source for singular predecessor planks

Index the actual plank roots by their own initial well-order, and use
ambient weak-square on that order. The chart tags are a club from the
weak-square list and one countable capacity level. Coherent predecessors
are actual initial segments of that same club. -/
namespace Formalizations.MeetingMADInner
open Set Cardinal Ordinal
open InfinitaryCombinatorics InfinitaryCombinatorics.MADTheory
open InfinitaryCombinatorics.MADTheory.ShelahPlate
open InfinitaryCombinatorics.Invariants InfinitaryCombinatorics.PCF
open InfinitaryCombinatorics.DoddJensen PcfProject

variable {κ : Cardinal.{0}} {Y : Set SIndex}

abbrev LocalIndex (κ : Cardinal) := (Order.succ κ).ord.ToType

/-- The actual roots have the full LOCAL successor order type. -/
theorem plankRoots_initial (P : Planks Y κ)
    (ord : InitialOrder Y (Order.succ κ)) (hk : ℵ₀ ≤ κ) :
    InitialOrder P.roots (Order.succ κ) := by
  have hcard : #P.roots = Order.succ κ := by
    apply le_antisymm
    · exact (mk_le_mk_of_subset (show P.roots ⊆ Y from P.mem)).trans_eq ord.1
    · by_contra! lt
      have hsmall : #P.roots ≤ κ := Order.lt_succ_iff.mp lt
      have hU : (⋃ j : P.roots, P.slab j.val) = Y := by
        apply Subset.antisymm
        · rintro x hx
          obtain ⟨j,hj⟩ := mem_iUnion.mp hx
          exact P.sub j.val j.property hj
        · intro x hx
          obtain ⟨j,hj,hm⟩ := P.cover x hx
          exact mem_iUnion.mpr ⟨⟨j,hj⟩,hm⟩
      have hsz := union_size hk hsmall (fun j : P.roots => (P.full j.val j.property).1.le)
      rw [hU,ord.1] at hsz
      exact (Order.lt_succ κ).not_ge hsz
  exact ⟨hcard,fun j hj => (mk_le_mk_of_subset (inter_subset_inter_left _ P.mem)).trans_lt
    (ord.2 j (P.mem j hj))⟩

structure RootIndex (P : Planks Y κ) where
  point : LocalIndex κ → P.roots
  mono : StrictMono point
  onto : Function.Surjective point

theorem rootIndex_exists (P : Planks Y κ)
    (ord : InitialOrder Y (Order.succ κ)) (hk : ℵ₀ ≤ κ) :
    Nonempty (RootIndex P) := by
  have hty : Ordinal.type ((· < ·) : LocalIndex κ → LocalIndex κ → Prop) = typeLT P.roots :=
    (Ordinal.type_toType _).trans (initialOrder_type (plankRoots_initial P ord hk)).symm
  obtain ⟨e⟩ := Ordinal.type_eq.mp hty
  exact ⟨⟨e,fun _ _ h => e.map_rel_iff.mpr h,e.surjective⟩⟩
/-- Select exactly an initial-order-sized channel from a larger set.
Using an order embedding, not an arbitrary cardinal injection, ensures
that every proper section of the channel has the required small size. -/
theorem initial_channel (A : Set SIndex) (ρ : Cardinal) (h : ρ ≤ #A) :
    ∃ C ⊆ A, InitialOrder C ρ := by
  have ht : Ordinal.type ((· < ·) : ρ.ord.ToType → ρ.ord.ToType → Prop) ≤ typeLT A := by
    rw [Ordinal.type_toType]
    exact (ord_le_ord.mpr h).trans (ord_le_type (α := A) LT.lt)
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp ht
  let f (x : ρ.ord.ToType) : SIndex := (e x).val
  have fm : StrictMono f := fun _ _ l => e.map_rel_iff.mpr l
  refine ⟨range f,range_subset_iff.mpr (fun x => (e x).property),?_,?_⟩
  · exact (mk_range_eq f fm.injective).trans (mk_ord_toType _)
  · rintro _ ⟨x,rfl⟩
    have he : (range f ∩ Iio (f x)) ⊆ f '' Iio x := by
      rintro _ ⟨⟨y,rfl⟩,ylt⟩
      exact ⟨y,fm.lt_iff_lt.mp ylt,rfl⟩
    exact (mk_le_mk_of_subset he).trans_lt (mk_image_le.trans_lt
      (((mk_Iio_lt x (by rw [mk_ord_toType,Ordinal.type_toType])).trans_eq (mk_ord_toType _))))

/-- A family of weak-square lists on the literal plank index order. -/
structure IndexSquare (κ : Cardinal.{0}) where
  family : LocalIndex κ → Set (Set (LocalIndex κ))
  system : SquareSystem κ family
  width : ∀ x ∈ StrictLimitPoints (univ : Set (LocalIndex κ)), #(family x) ≤ κ

theorem indexSquare_of_noInnerMeasurable (no : ¬ HasInnerMeasurable.{0})
    (hκ : κ.IsSingular) :
    Nonempty (IndexSquare κ) := by
  have hw := weakSquare_of_noInnerMeasurable no hκ
  change SquareWidth κ (· ≤ κ) (Order.succ κ).ord.ToType at hw
  obtain ⟨F,hF,hw⟩ := hw
  exact ⟨⟨F,hF,hw⟩⟩

/-- Actual club and capacity tags, with all validity fields as proofs. -/
structure SquareTag (W : IndexSquare κ) (levels : ℕ → Cardinal.{0}) where
  point : LocalIndex κ
  C : Set (LocalIndex κ)
  n : ℕ
  limit : point ∈ StrictLimitPoints (univ : Set (LocalIndex κ))
  member : C ∈ W.family point
  small : #C ≤ levels n

variable (W : IndexSquare κ) (levels : ℕ → Cardinal.{0})

theorem SquareTag.club (t : SquareTag W levels) : ClubBelow t.C t.point :=
  ((W.system t.point t.limit).2 t.C t.member).1

theorem SquareTag.orderBound (t : SquareTag W levels) : typeLT t.C ≤ κ.ord :=
  ((W.system t.point t.limit).2 t.C t.member).2.1

/-- Coherent initial-segment tags actually belong to the original lists;
there is no new image or pseudo-club assumption. -/
noncomputable def SquareTag.prefix (t : SquareTag W levels) (x : LocalIndex κ)
    (hx : x < t.point) (ha : x ∈ StrictLimitPoints t.C) : SquareTag W levels where
  point := x
  C := t.C ∩ Iio x
  n := t.n
  limit := strictLimitPoints_mono (subset_univ _) ha
  member := ((W.system t.point t.limit).2 t.C t.member).2.2 x hx ha
  small := (mk_le_mk_of_subset inter_subset_left).trans t.small

/-- All genuine predecessor tags are indexed by points of the club. -/
noncomputable def SquareTag.predecessors (t : SquareTag W levels) : Set (SquareTag W levels) :=
  range (fun x : {x : LocalIndex κ // x < t.point ∧ x ∈ StrictLimitPoints t.C} =>
    t.prefix W levels x.val x.property.1 x.property.2)

theorem SquareTag.predecessors_card (t : SquareTag W levels) :
    #(t.predecessors W levels) ≤ levels t.n := by
  have he : #{x : LocalIndex κ // x < t.point ∧ x ∈ StrictLimitPoints t.C} ≤ #t.C :=
    mk_le_of_injective (f := fun x => (⟨x.val,(t.club W levels).2.2 x.val x.property.1 x.property.2⟩ : t.C))
      (fun _ _ h => Subtype.ext (congrArg (fun z : t.C => z.val) h))
  exact mk_range_le.trans (he.trans t.small)

theorem SquareTag.predecessor_at {t q : SquareTag W levels}
    (hq : q ∈ t.predecessors W levels) : q.point < t.point ∧ q.n = t.n := by
  obtain ⟨x,rfl⟩ := hq
  exact ⟨x.property.1,rfl⟩

/-- There are at most κ genuine tags at any fixed root (all n included). -/
theorem squareTagsAt_card (hk : ℵ₀ ≤ κ) (x : LocalIndex κ) :
    #{t : SquareTag W levels // t.point = x} ≤ κ := by
  by_cases hl : x ∈ StrictLimitPoints (univ : Set (LocalIndex κ))
  · have hprod : #(ℕ × W.family x) ≤ κ := by
      rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_nat]
      exact (mul_le_mul' hk (W.width x hl)).trans_eq (mul_eq_self hk)
    have hi : #{t : SquareTag W levels // t.point = x} ≤ #(ℕ × W.family x) := by
      apply mk_le_of_injective (f := fun t => (t.val.n, ⟨t.val.C,by simpa only [t.property] using t.val.member⟩))
      intro t q h
      apply Subtype.ext
      have hn := congrArg Prod.fst h
      have hC := congrArg (fun a : ℕ × W.family x => a.2.val) h
      have he : t.val.point = q.val.point := t.property.trans q.property.symm
      cases t with
      | mk t ht =>
        cases q with
        | mk q hq =>
          cases t
          cases q
          simp_all
    exact hi.trans hprod
  · have : IsEmpty {t : SquareTag W levels // t.point = x} :=
      ⟨fun t => hl (t.property ▸ t.val.limit)⟩
    simp

/-- An increasing cofinal sequence of regular capacities at a singular
predecessor of countable cofinality. -/
structure ReaderLevels (κ : Cardinal) where
  val : ℕ → Cardinal
  mono : Monotone val
  regular : ∀ n, (val n).IsRegular
  large : ∀ n, boundingNumber ≤ val n
  below : ∀ n, val n < κ
  cofinal : ∀ ξ < κ, ∃ n, ξ < val n

theorem ReaderLevels.cof {κ : Cardinal} (L : ReaderLevels κ) (n : ℕ) :
    ℵ₀ < (L.val n).ord.cof := by
  rw [(L.regular n).cof_ord]
  exact aleph0_lt_boundingNumber.trans_le (L.large n)

theorem readerLevels_exists (hκ : κ.IsSingular) (hc : κ.ord.cof = ℵ₀)
    (hb : boundingNumber ≤ κ) : Nonempty (ReaderLevels κ) := by
  have hb' : boundingNumber < κ := hb.lt_of_ne (fun eq => hκ.not_isRegular (eq ▸ boundingNumber_regular))
  obtain ⟨S,a,hS,ha,_⟩ := singular_factors hκ
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.mk_nat.trans (hS.trans hc).symm)
  let m : ℕ → Cardinal := Nat.rec (a (e 0)) (fun n c => max c (a (e (n+1))))
  have hm (n : ℕ) : a (e n) ≤ m n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_right _ _
  have mm : Monotone m := monotone_nat_of_le_succ (fun n => le_max_left _ _)
  have mlt (n : ℕ) : m n < κ := by
    induction n with
    | zero => exact ha.below _
    | succ n ih => exact max_lt ih (ha.below _)
  let L (n : ℕ) := Order.succ (max boundingNumber (m n))
  refine ⟨⟨L,fun i j hij => Order.succ_le_succ (max_le_max le_rfl (mm hij)),
    fun n => isRegular_succ (aleph0_lt_boundingNumber.le.trans (le_max_left _ _)),
    fun n => (le_max_left _ _).trans (Order.le_succ _),
    fun n => hκ.isSuccLimit.succ_lt (max_lt hb' (mlt n)),?_⟩⟩
  intro ξ hξ
  obtain ⟨s,hs⟩ := ha.tend ξ hξ
  obtain ⟨n,rfl⟩ := e.surjective s
  exact ⟨n,(hs _ le_rfl).trans_le ((hm n).trans ((le_max_right _ _).trans (Order.le_succ _)))⟩

/-- Small monotone seed sets exhaust the actual prefix before a root. -/
structure GradedSeeds {κ : Cardinal} {Y : Set SIndex} {P : Planks Y κ}
    (I : RootIndex P) (L : ReaderLevels κ) where
  seed : LocalIndex κ → ℕ → Set SIndex
  below : ∀ x n, seed x n ⊆ Y ∩ Iio (I.point x).val
  card : ∀ x n, #(seed x n) ≤ L.val n
  mono : ∀ x, Monotone (seed x)
  cover : ∀ x z, z ∈ Y → z < (I.point x).val → ∃ n, z ∈ seed x n

theorem gradedSeeds_exists {Y : Set SIndex} {P : Planks Y κ}
    (ord : InitialOrder Y (Order.succ κ)) (I : RootIndex P) (L : ReaderLevels κ) :
    Nonempty (GradedSeeds I L) := by
  have hcard (x : LocalIndex κ) : #↑(Y ∩ Iio (I.point x).val : Set SIndex) ≤ #κ.ord.ToType := by
    rw [mk_ord_toType,← Order.lt_succ_iff]
    exact ord.2 (I.point x).val (P.mem _ (I.point x).property)
  let e (x : LocalIndex κ) := Classical.choice ((Cardinal.le_def _ _).mp (hcard x))
  let Q (n : ℕ) : Set κ.ord.ToType := {a | typein LT.lt a < (L.val n).ord}
  have qcard (n : ℕ) : #(Q n) ≤ L.val n := by
    rw [← mk_ord_toType (L.val n)]
    exact mk_le_of_injective (f := fun a : Q n =>
      Ordinal.ToType.mk ⟨typein LT.lt a.val,a.property⟩)
      (fun _ _ h => Subtype.ext (typein_injective _ (congrArg Subtype.val (Ordinal.ToType.mk.injective h))))
  let D (x : LocalIndex κ) (n : ℕ) : Set SIndex :=
    Subtype.val '' (e x ⁻¹' Q n)
  refine ⟨⟨D,fun x n => image_subset_iff.mpr (fun a _ => a.property),?_ ,?_ ,?_⟩⟩
  · intro x n
    exact (mk_image_le.trans (mk_le_of_injective (f := fun a : e x ⁻¹' Q n =>
      (⟨e x a.val,a.property⟩ : Q n))
      (fun _ _ h => Subtype.ext ((e x).injective (congrArg Subtype.val h))))).trans (qcard n)
  · intro x n m hnm
    exact image_mono (preimage_mono (fun a ha => show a ∈ Q m from (show typein LT.lt a < (L.val n).ord from ha).trans_le (ord_le_ord.mpr (L.mono hnm))))
  · intro x z hzy hz
    let a := e x ⟨z,hzy,hz⟩
    have hlo : (typein LT.lt a).card < κ := lt_ord.mp ((typein_lt_type LT.lt a).trans_eq (type_toType _))
    obtain ⟨n,hn⟩ := L.cofinal _ hlo
    exact ⟨n,⟨⟨z,hzy,hz⟩,lt_ord.mpr hn,rfl⟩⟩

/-- Disjoint same-size channels for any index set of size at most the
physical channel's infinite cardinal. -/
theorem indexed_channels {K : Type} (A : Set SIndex) (hA : ℵ₀ ≤ #A) (hK : #K ≤ #A) :
    ∃ ch : K → Set SIndex,
      (∀ i, ch i ⊆ A ∧ #(ch i) = #A) ∧
      ∀ i j, i ≠ j → Disjoint (ch i) (ch j) := by
  have hprod : #(K × A) ≤ #A := by
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id]
    exact (mul_le_mul' hK le_rfl).trans_eq (mul_eq_self hA)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hprod
  let f (i : K) (x : A) : SIndex := (e (i,x)).val
  refine ⟨fun i => range (f i),fun i => ⟨range_subset_iff.mpr fun x => (e (i,x)).property,?_⟩,?_⟩
  · exact mk_range_eq _ (fun x y h => congrArg Prod.snd (e.injective (Subtype.ext h)))
  · intro i j hij
    rw [Set.disjoint_left]
    rintro z ⟨x,rfl⟩ ⟨y,hy⟩
    exact hij (congrArg Prod.fst (e.injective (Subtype.ext hy.symm)))

/-- The actual reserved channel for every genuine square tag, using
only the designated full-cardinality channel of its local plank. -/
theorem squareTag_slots {Y : Set SIndex} {P : Planks Y κ} (I : RootIndex P)
    (L : ReaderLevels κ) (W : IndexSquare κ) (hk : ℵ₀ ≤ κ)
    (A : LocalIndex κ → Set SIndex)
    (hA : ∀ x, A x ⊆ P.slab (I.point x).val ∧ #(A x) = κ) :
    ∃ slots : SquareTag W L.val → Set SIndex,
      (∀ t, slots t ⊆ A t.point ∧ InitialOrder (slots t) (L.val t.n)) ∧
      ∀ t q, t ≠ q → Disjoint (slots t) (slots q) := by
  let K (x : LocalIndex κ) := {t : SquareTag W L.val // t.point = x}
  have cap (x : LocalIndex κ) : ℵ₀ ≤ #(A x) := hk.trans_eq (hA x).2.symm
  have tk (x : LocalIndex κ) : #(K x) ≤ #(A x) :=
    (squareTagsAt_card W L.val hk x).trans_eq (hA x).2.symm
  choose ch hch sep using fun x => indexed_channels (A x) (cap x) (tk x)
  let base (t : SquareTag W L.val) : Set SIndex := ch t.point ⟨t,rfl⟩
  have sz (t : SquareTag W L.val) : L.val t.n ≤ #(base t) :=
    (L.below t.n).le.trans_eq (((hch t.point ⟨t,rfl⟩).2.trans (hA t.point).2).symm)
  choose slots hsub hord using fun t => initial_channel (base t) (L.val t.n) (sz t)
  refine ⟨slots,fun t => ⟨(hsub t).trans (hch t.point ⟨t,rfl⟩).1,hord t⟩,?_⟩
  intro t q hneq
  by_cases eq : t.point = q.point
  · have d : Disjoint (base t) (base q) := by
      classical
      change Disjoint (ch t.point ⟨t,rfl⟩) (ch q.point ⟨q,rfl⟩)
      have h := sep t.point (⟨t,rfl⟩ : K t.point) (⟨q,eq.symm⟩ : K t.point)
        (fun he => hneq (congrArg Subtype.val he))
      have he (x : LocalIndex κ) (hx : q.point = x) :
          ch q.point ⟨q,rfl⟩ = ch x ⟨q,hx⟩ := by
        subst x
        rfl
      rw [he t.point eq.symm]
      exact h
    exact d.mono (hsub t) (hsub q)
  · rw [Set.disjoint_left]
    intro z hz hq
    have ht' := (hA t.point).1 ((hch t.point ⟨t,rfl⟩).1 (hsub t hz))
    have hq' := (hA q.point).1 ((hch q.point ⟨q,rfl⟩).1 (hsub q hq))
    exact eq (I.mono.injective (Subtype.ext (P.unique (I.point t.point).property
      (I.point q.point).property ht' hq')))

/-- Remember exactly which actual source and slot channel generated
the chart system; these equations are used by the derived limit proof. -/
structure SquareChartBook {Y : Set SIndex} {P : Planks Y κ}
    (I : RootIndex P) (L : ReaderLevels κ) (W : IndexSquare κ)
    (D : GradedSeeds I L) (A : LocalIndex κ → Set SIndex) where
  system : ChartSystem (SquareTag W L.val)
  root_eq : ∀ t, system.root t = (I.point t.point).val
  cap_eq : ∀ t, system.cap t = L.val t.n
  seed_eq : ∀ t, system.seed t = ⋃ a : t.C, D.seed a.val t.n
  pred_eq : ∀ t, system.pred t = t.predecessors W L.val
  slotSource : ∀ t, system.slots t ⊆ A t.point

theorem squareChartBook_exists {Y : Set SIndex} {P : Planks Y κ} (I : RootIndex P)
    (L : ReaderLevels κ) (W : IndexSquare κ) (D : GradedSeeds I L) (hk : ℵ₀ ≤ κ)
    (A : LocalIndex κ → Set SIndex)
    (hA : ∀ x, A x ⊆ P.slab (I.point x).val ∧ #(A x) = κ) :
    Nonempty (SquareChartBook I L W D A) := by
  obtain ⟨slots,hs,hd⟩ := squareTag_slots I L W hk A hA
  let root (t : SquareTag W L.val) := (I.point t.point).val
  let seed (t : SquareTag W L.val) := ⋃ a : t.C, D.seed a.val t.n
  let R : ChartSystem (SquareTag W L.val) := {
    root := root
    cap := fun t => L.val t.n
    large := fun t => L.large t.n
    cof := fun t => L.cof t.n
    slots := slots
    slotsOrder := fun t => (hs t).2
    later := fun t x hx => P.ge (I.point t.point).val (I.point t.point).property x
      ((hA t.point).1 ((hs t).1 hx))
    distinct := hd
    seed := seed
    seedCard := fun t => union_size (aleph0_lt_boundingNumber.le.trans (L.large t.n)) t.small
      (fun a => D.card a.val t.n)
    seedBelow := by
      intro t x hx
      obtain ⟨a,ha⟩ := mem_iUnion.mp hx
      exact (show x < (I.point a.val).val from (D.below a.val t.n ha).2).trans
        (show (I.point a.val).val < (I.point t.point).val from
          I.mono ((t.club W L.val).1 a.property))
    pred := fun t => t.predecessors W L.val
    predCard := fun t => t.predecessors_card W L.val
    earlier := fun t q hq => I.mono (SquareTag.predecessor_at W L.val hq).1
    predCap := fun t q hq => ((SquareTag.predecessor_at W L.val hq).2 ▸ le_rfl)
    predSlots := by
      intro t q hq x hx
      exact P.before _ (I.point q.point).property _ (I.point t.point).property
        (I.mono (SquareTag.predecessor_at W L.val hq).1) x ((hA q.point).1 ((hs q).1 hx)) }
  exact ⟨⟨R,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun t => (hs t).1⟩⟩

end Formalizations.MeetingMADInner

#print axioms Formalizations.MeetingMADInner.plankRoots_initial
#print axioms Formalizations.MeetingMADInner.rootIndex_exists
#print axioms Formalizations.MeetingMADInner.initial_channel
#print axioms Formalizations.MeetingMADInner.indexSquare_of_noInnerMeasurable
#print axioms Formalizations.MeetingMADInner.SquareTag.predecessors_card
#print axioms Formalizations.MeetingMADInner.squareTagsAt_card
#print axioms Formalizations.MeetingMADInner.readerLevels_exists
#print axioms Formalizations.MeetingMADInner.gradedSeeds_exists

#print axioms Formalizations.MeetingMADInner.indexed_channels
#print axioms Formalizations.MeetingMADInner.squareTag_slots
#print axioms Formalizations.MeetingMADInner.squareChartBook_exists
