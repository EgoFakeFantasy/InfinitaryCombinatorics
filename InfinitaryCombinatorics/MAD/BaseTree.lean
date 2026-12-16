import InfinitaryCombinatorics.MAD.BaseTreeWidth

/-!
# Base trees on the infinite subsets of ω modulo finite

The special case of the Balcar–Pelant–Simon base tree theorem stated
as Theorem 4.1 of Hrušák et al., *Pseudocompactness of hyperspaces*.
Compare the recursion in Balcar–Doucha–Hrušák, arXiv:1211.3350, Theorem 2.1.

Levels are indexed by the initial ordinal of 𝔥; each is a maximal
antichain. The order on nodes is reverse almost containment. Strictness,
unique predecessors, continuum branching and density are properties of
the actual subsets of ℕ. We can also prescribe a dense requirement
at every level; these dense sets need not be downward closed.
-/

namespace InfinitaryCombinatorics.BaseTree
open Set Cardinal Invariants MADTheory

abbrev Rows := Height → Set (Set ℕ)

/-- A base tree for ([ω]^ω, ⊆*), given by its levels.
For each node at level j the strict ancestors comprise exactly
one member of each level i < j; uniqueness follows from maximal
antichainhood, not from a separate choice of parents. -/
structure IsBase (T : Rows) : Prop where
  maximal : ∀ i, MaximalOn (T i) univ
  earlier : ∀ i j, i < j → ∀ y ∈ T j, ∃ x ∈ T i, AlmostSubset y x ∧ ¬ AlmostSubset x y
  branching : ∀ i j, i ⋖ j → ∀ x ∈ T i, #{y ∈ T j | AlmostSubset y x} = 𝔠
  dense : ModFinDense (⋃ i, T i)

/-- Every condition in a dense requirement has its own downward
cone. The requirement itself may not be downward closed. -/
theorem open_requirement {D : Set (Set ℕ)} (hd : ModFinDense D) :
    DenseOpen (cones D) := by
  refine ⟨fun _ hx => hx.1,?_,?_⟩
  · rintro x ⟨_,a,ha,hx⟩ y hy hs
    exact ⟨hy,a,ha,hs.trans hx⟩
  · intro x hx
    obtain ⟨b,hb,hx'⟩ := hd.2 x hx
    have hbi : (b ∩ x).Infinite :=
      ((AlmostSubset.refl _).inter hx').infinite (hd.1 b hb)
    exact ⟨_,⟨hbi,b,hb,almostSubset_of_subset inter_subset_left⟩,inter_subset_right⟩

private theorem both {D E : Set (Set ℕ)} (hd : DenseOpen D) (he : DenseOpen E) :
    DenseOpen (D ∩ E) := by
  refine ⟨fun x hx => hd.1 _ hx.1,fun x hx y hy hs =>
    ⟨hd.2.1 x hx.1 _ hy hs,he.2.1 x hx.2 _ hy hs⟩, fun x hx => ?_⟩
  obtain ⟨y,hy,hyx⟩ := hd.2.2 _ hx
  obtain ⟨z,hz,hzy⟩ := he.2.2 _ (hd.1 _ hy)
  exact ⟨z,⟨hd.2.1 _ hy _ (he.1 _ hz) (almostSubset_of_subset hzy),hz⟩,hzy.trans hyx⟩

/-- Refine a maximal antichain, imposing a possibly different
dense open requirement on each cell. -/
def localized (F : Set (Set ℕ)) (D : Set ℕ → Set (Set ℕ)) : Set (Set ℕ) :=
  {x : Set ℕ | x.Infinite ∧ ∃ a ∈ F, AlmostSubset x a ∧ x ∈ D a}

theorem localized_dense {F : Set (Set ℕ)} (hf : MaximalOn F univ)
    {D : Set ℕ → Set (Set ℕ)} (hd : ∀ a ∈ F, DenseOpen (D a)) :
    DenseOpen (localized F D) := by
  refine ⟨fun _ hx => hx.1,?_,?_⟩
  · rintro x ⟨_,a,ha,hx,hx'⟩ y hy hs
    exact ⟨hy,a,ha,hs.trans hx,(hd _ ha).2.1 _ hx' _ hy hs⟩
  · intro x hx
    obtain ⟨a,ha,hi⟩ := (maximalOn_univ_iff.mp hf).2 x hx
    obtain ⟨y,hy,hs⟩ := (hd a ha).2.2 _ hi
    exact ⟨y,⟨(hd a ha).1 _ hy,a,ha,almostSubset_of_subset
      (hs.trans inter_subset_right),hy⟩,hs.trans inter_subset_left⟩

/-- A maximal antichain refining the localized requirement
already enforces the specified test on the unique old cell. -/
theorem at_cell {F G : Set (Set ℕ)} {D : Set ℕ → Set (Set ℕ)}
    (hf : MaximalOn F univ) (hs : G ⊆ localized F D)
    {a x : Set ℕ} (ha : a ∈ F) (hx : x ∈ G) (hi : (x ∩ a).Infinite) :
    AlmostSubset x a ∧ x ∈ D a := by
  obtain ⟨_,b,hb,hxb,hD⟩ := hs hx
  have e := shared (maximalOn_univ_iff.mp hf).1 ha hb hi
    (almostSubset_of_subset inter_subset_right)
    ((almostSubset_of_subset inter_subset_left).trans hxb)
  exact e.symm ▸ (show AlmostSubset x b ∧ x ∈ D b from ⟨hxb,hD⟩)

/-- Route continuum many density tests through 𝔥 rows. In any
corresponding maximal antichains, the union is automatically dense. -/
theorem routing :
    ∃ R : Rows, (∀ i, DenseOpen (R i)) ∧
      ∀ T : Rows, (∀ i, MaximalOn (T i) univ) → (∀ i, T i ⊆ R i) →
        ModFinDense (⋃ i, T i) := by
  classical
  obtain ⟨B,j,f,hb,hf,hm⟩ := allocation
  let q (b : Set ℕ) := (Function.invFun f b).1
  let R (i : Height) := localized (B i) (fun b => decision (q b))
  refine ⟨R,fun i => localized_dense (hb i) (fun _ _ => decision_dense _),fun T ht hs => ?_⟩
  refine ⟨?_,fun X hx => ?_⟩
  · intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact (maximalOn_univ_iff.mp (ht i)).1.1 y hi
  let b := f (X,∅)
  have qb : q b = X := congrArg Prod.fst (Function.leftInverse_invFun hf (X,∅))
  obtain ⟨hb',hi⟩ := hm X hx ∅
  obtain ⟨y,hy,hxy⟩ := (maximalOn_univ_iff.mp (ht (j X))).2 _ hi
  have h1 : (y ∩ b).Infinite := by apply hxy.mono; exact fun _ e => ⟨e.2,e.1.2⟩
  have h2 : (y ∩ X).Infinite := by apply hxy.mono; exact fun _ e => ⟨e.2,e.1.1⟩
  have hy' : y ∈ decision (q b) := (at_cell (hb _) (hs _) hb' hy h1).2
  rw [qb] at hy'
  exact ⟨y,mem_iUnion.mpr ⟨_,hy⟩,not_infinite.mp (fun h => hy'.2 ⟨h2,h⟩)⟩

/-- A single dense requirement on each given row guarantees
strict refinement and continuum many descendants of *every* cell. -/
theorem split_requirement {F : Set (Set ℕ)} (hf : MaximalOn F univ) :
    ∃ D, DenseOpen D ∧ ∀ G, MaximalOn G univ → G ⊆ D →
      (∀ y ∈ G, ∃ x ∈ F, AlmostSubset y x ∧ ¬ AlmostSubset x y) ∧
      ∀ x ∈ F, #{y ∈ G | AlmostSubset y x} = 𝔠 := by
  classical
  obtain ⟨B,j,f,hb,hfinj,hm⟩ := allocation
  let D := localized F (fun x => cones (B (j x)))
  refine ⟨D,localized_dense hf (fun x _ => cones_dense (hb (j x))),fun G hg hs => ?_⟩
  have cell (x) (hx : x ∈ F) (z) :
      ∃ y ∈ G, AlmostSubset y x ∧ AlmostSubset y (f (x,z)) := by
    obtain ⟨hz,hi⟩ := hm x ((maximalOn_univ_iff.mp hf).1.1 _ hx) z
    obtain ⟨y,hy,hxy⟩ := (maximalOn_univ_iff.mp hg).2 _ hi
    obtain ⟨hyx,_,b,hb',hyb⟩ :=
      at_cell hf hs hx hy (hxy.mono (show (_ ∩ f (x,z)) ∩ y ⊆ y ∩ x from
        fun _ h => ⟨h.2,h.1.1⟩))
    have eq := shared (maximalOn_univ_iff.mp (hb _)).1 hz hb' hxy
      (almostSubset_of_subset (inter_subset_left.trans inter_subset_right))
      ((almostSubset_of_subset inter_subset_right).trans hyb)
    exact ⟨y,hy,hyx,eq.symm ▸ hyb⟩
  have width (x) (hx : x ∈ F) : #{y ∈ G | AlmostSubset y x} = 𝔠 := by
    choose y hy hyx hyf using cell x hx
    let g (z : Set ℕ) : {y ∈ G | AlmostSubset y x} := ⟨y z,hy z,hyx z⟩
    have hi : Function.Injective g := by
      intro z w eq
      have e : y z = y w := congrArg Subtype.val eq
      have h' := hyf w
      rw [← e] at h'
      have hf' := hm x ((maximalOn_univ_iff.mp hf).1.1 _ hx)
      exact congrArg Prod.snd (hfinj (shared (maximalOn_univ_iff.mp (hb _)).1
        (hf' z).1 (hf' w).1 ((maximalOn_univ_iff.mp hg).1.1 _ (hy z)) (hyf z) h'))
    exact le_antisymm ((mk_set_le _).trans_eq mk_set_nat)
      (mk_set_nat.ge.trans (mk_le_of_injective hi))
  refine ⟨fun y hy => ?_,width⟩
  obtain ⟨_,x,hx,hyx,_⟩ := hs hy
  refine ⟨x,hx,hyx,fun hxy => ?_⟩
  have sub : {z ∈ G | AlmostSubset z x} ⊆ {y} := by
    rintro z ⟨hz,hzx⟩
    exact shared (maximalOn_univ_iff.mp hg).1 hz hy
      ((maximalOn_univ_iff.mp hg).1.1 _ hz) (.refl _) (hzx.trans hxy)
  exact aleph0_lt_continuum.not_ge ((width x hx).ge.trans
    (le_aleph0_iff_set_countable.mpr ((countable_singleton _).mono sub)))

private abbrev Row := {A : Set (Set ℕ) // MaximalOn A univ}

/-- Balcar–Pelant–Simon for the mod-finite order with arbitrary
prescribed dense requirements. This holds also when 𝔥 < 𝔠.
Each member of level i refines an element of the i-th requirement,
not merely of its regular open completion. -/
theorem exists_refining (D : Rows) (hd : ∀ i, ModFinDense (D i)) :
    ∃ T : Rows, IsBase T ∧ ∀ i, T i ⊆ cones (D i) := by
  classical
  obtain ⟨R,hr,route⟩ := routing
  choose split hs hb using fun F : Row => split_requirement F.property
  have pick (i : Height) (p : Iio i → Row) :
      ∃ F : Row, F.val ⊆ R i ∧ F.val ⊆ cones (D i) ∧
        ∀ j, F.val ⊆ split (p j) := by
    have h := common_dense (smaller i) (D := fun j => split (p j)) (fun j => hs (p j))
    obtain ⟨G,hg,hm⟩ := (both (both (hr i) (open_requirement (hd i))) h).modFinDense.maximal
    exact ⟨⟨G,hm⟩,fun _ hx => (hg hx).1.1,fun _ hx => (hg hx).1.2,
      fun j _ hx => (hg hx).2.2 j⟩
  let F : Height → Row := wellFounded_lt.fix
    fun i v => (pick i fun j => v j.val j.property).choose
  let T (i : Height) := (F i).val
  have ok (i) : T i ⊆ R i ∧ T i ⊆ cones (D i) ∧ ∀ j < i, T i ⊆ split (F j) := by
    have e : F i = (pick i (fun j => F j.val)).choose := WellFounded.fix_eq _ _ _
    have h := (pick i (fun j => F j.val)).choose_spec
    rw [← e] at h
    exact ⟨h.1,h.2.1,fun j hj => h.2.2 ⟨j,hj⟩⟩
  have ht (i) : MaximalOn (T i) univ := (F i).property
  exact ⟨T,⟨ht,
    fun i j hij => (hb (F i) _ (ht j) ((ok j).2.2 i hij)).1,
    fun i j hij => (hb (F i) _ (ht j) ((ok j).2.2 i hij.lt)).2,
    route T ht (fun i => (ok i).1)⟩,fun i => (ok i).2.1⟩

theorem exists_base : ∃ T : Rows, IsBase T := by
  let D := {x : Set ℕ | x.Infinite}
  have hd : ModFinDense D := ⟨fun _ h => h,fun x hx => ⟨x,hx,.refl _⟩⟩
  obtain ⟨T,ht,_⟩ := exists_refining (fun _ => D) (fun _ => hd)
  exact ⟨T,ht⟩

namespace IsBase
variable {T : Rows} (h : IsBase T) {i j : Height} {x y : Set ℕ}
include h

theorem cell_infinite (hx : x ∈ T i) : x.Infinite :=
  (maximalOn_univ_iff.mp (h.maximal i)).1.1 _ hx

theorem cell_eq (hx : x ∈ T i) (hy : y ∈ T i) (he : (x ∩ y).Infinite) : x = y :=
  shared (maximalOn_univ_iff.mp (h.maximal i)).1 hx hy he
    (almostSubset_of_subset inter_subset_left) (almostSubset_of_subset inter_subset_right)

/-- Compatibility of two nodes forces actual ancestry in the prescribed
order, with equality only on a common level. -/
theorem comparable (hij : i < j) (hx : x ∈ T i) (hy : y ∈ T j)
    (he : (x ∩ y).Infinite) : AlmostSubset y x ∧ ¬ AlmostSubset x y := by
  obtain ⟨a,ha,hya,han⟩ := h.earlier i j hij y hy
  have e := shared (maximalOn_univ_iff.mp (h.maximal i)).1 hx ha he
    (almostSubset_of_subset inter_subset_left)
    ((almostSubset_of_subset inter_subset_right).trans hya)
  subst a
  exact ⟨hya,han⟩

theorem level_le (hx : x ∈ T i) (hy : y ∈ T j) (he : AlmostSubset y x) : i ≤ j := by
  by_contra! hji
  exact (h.comparable hji hy hx ((AlmostSubset.refl y).inter he |>.infinite
    (h.cell_infinite hy))).2 he

theorem level_unique (hx : x ∈ T i) (hy : x ∈ T j) : i = j :=
  le_antisymm (h.level_le hx hy (.refl _)) (h.level_le hy hx (.refl _))

theorem predecessor (hij : i < j) (hy : y ∈ T j) :
    ∃! x, x ∈ T i ∧ AlmostSubset y x := by
  obtain ⟨x,hx,hyx,_⟩ := h.earlier i j hij y hy
  exact ⟨x,⟨hx,hyx⟩,fun _ hz => shared (maximalOn_univ_iff.mp (h.maximal i)).1
    hz.1 hx (h.cell_infinite hy) hz.2 hyx⟩

/-- For a node on level j the whole strict predecessor set, with the
reverse mod-finite order, has order type exactly the initial segment
below j. This checks the tree order without choosing an extra order on
representatives. -/
theorem ancestor_order (hy : y ∈ T j) :
    ∃ f : Iio j → Set ℕ, (∀ i, f i ∈ T i.val) ∧ Function.Injective f ∧
      range f = {x | x ∈ ⋃ i, T i ∧ AlmostSubset y x ∧ ¬ AlmostSubset x y} ∧
      ∀ i k, i ≤ k ↔ AlmostSubset (f k) (f i) := by
  choose f hf hs hn using fun i : Iio j => h.earlier i.val j i.property y hy
  have hi : Function.Injective f := by
    intro i k e
    exact Subtype.ext (h.level_unique (hf i) (e.symm ▸ hf k : f i ∈ T k.val))
  refine ⟨f,hf,hi,?_,fun i k => ⟨fun hik => ?_,fun e => h.level_le (hf i) (hf k) e⟩⟩
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨mem_iUnion.mpr ⟨_,hf i⟩,hs i,hn i⟩
    · rintro ⟨hx,hyx,hxy⟩
      obtain ⟨i,hix⟩ := mem_iUnion.mp hx
      have hij : i < j := by
        rcases (h.level_le hix hy hyx).eq_or_lt with rfl | lt
        · have e := h.cell_eq hix hy ((hyx.inter (.refl _)).infinite (h.cell_infinite hy))
          exact (hxy (e ▸ AlmostSubset.refl x)).elim
        · exact lt
      exact ⟨⟨i,hij⟩,shared (maximalOn_univ_iff.mp (h.maximal i)).1 (hf ⟨i,hij⟩) hix
        (h.cell_infinite hy) (hs ⟨i,hij⟩) hyx⟩
  · rcases hik.eq_or_lt with rfl | lt
    · exact .refl _
    · exact (h.comparable lt (hf i) (hf k)
        (((hs i).inter (hs k)).infinite (h.cell_infinite hy))).1

end IsBase

/-- A branch is an inclusion-maximal chain of actual nodes for
reverse almost containment. -/
def IsBranch (T : Rows) (C : Set (Set ℕ)) : Prop :=
  C ⊆ ⋃ i, T i ∧
  (∀ x ∈ C, ∀ y ∈ C, AlmostSubset y x ∨ AlmostSubset x y) ∧
  ∀ x ∈ ⋃ i, T i, (∀ y ∈ C, AlmostSubset y x ∨ AlmostSubset x y) → x ∈ C

def Cofinal (T : Rows) (C : Set (Set ℕ)) : Prop :=
  ∀ i, ∃ j ≥ i, ∃ x ∈ T j, x ∈ C

/-- A continuum-size branch cannot be bounded in height. -/
theorem cofinal_of_card {T : Rows} (h : IsBase T)
    {C : Set (Set ℕ)} (hc : IsBranch T C) (he : #C = 𝔠) : Cofinal T C := by
  classical
  choose r hr using fun x : C => mem_iUnion.mp (hc.1 x.property)
  have hi : Function.Injective r := by
    intro x y eq
    have hy : y.val ∈ T (r x) := by rw [eq]; exact hr y
    apply Subtype.ext
    apply h.cell_eq (hr x) hy
    rcases hc.2.1 _ x.property _ y.property with hs|hs
    · exact (hs.inter (.refl _)).infinite (h.cell_infinite hy)
    · exact ((AlmostSubset.refl _).inter hs).infinite (h.cell_infinite (hr x))
  intro i
  by_contra! hn
  have sub : range r ⊆ Iio i := by
    rintro _ ⟨x,rfl⟩
    exact lt_of_not_ge fun hs => hn _ hs _ (hr x) x.property
  have eq : #(range r) = 𝔠 := (mk_range_eq r hi).trans he
  exact (smaller i).not_ge (height_le_continuum.trans (eq.ge.trans (mk_le_mk_of_subset sub)))

/-- A generic filter for the rows of any base tree yields a branch
meeting every level, not merely an unbounded sequence of indices. -/
theorem branch_of_fa (h : ModFinFA (Set ℕ)) {T : Rows} (ht : IsBase T) :
    ∃ C, IsBranch T C ∧ #C = 𝔠 ∧ ∀ i, ∃ x ∈ T i, x ∈ C := by
  have hcard : #Height = 𝔠 := (mk_ord_toType _).trans (fa_height h)
  have h' : ModFinFA Height :=
    modFinFA_iff_lt_novak.mpr (hcard.trans_lt (TBE.PsiSpace.continuum_FA_iff.mp h))
  obtain ⟨G,hg,hG⟩ := h' (fun i => cones (T i))
    (fun i => (cones_dense (ht.maximal i)).modFinDense)
  have pick (i) : ∃ x ∈ T i, x ∈ G := by
    obtain ⟨a,⟨_,x,hx,hax⟩,ha⟩ := hG i
    exact ⟨x,hx,hg.2.2.1 a ha _ hax⟩
  choose x hx hmem using pick
  have inj : Function.Injective x := by
    intro i j eq
    exact ht.level_unique (hx i) (eq.symm ▸ hx j : x i ∈ T j)
  refine ⟨range x,⟨range_subset_iff.mpr (fun i => mem_iUnion.mpr ⟨i,hx i⟩),?_,?_⟩,
    (mk_range_eq x inj).trans hcard,fun i => ⟨_,hx i,mem_range_self _⟩⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    obtain ⟨a,ha,hi,hj⟩ := hg.2.2.2 _ (hmem i) _ (hmem j)
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact Or.inl (ht.comparable lt (hx i) (hx j) ((hi.inter hj).infinite (hg.2.1 a ha))).1
    · exact Or.inl (.refl _)
    · exact Or.inr (ht.comparable gt (hx j) (hx i) ((hj.inter hi).infinite (hg.2.1 a ha))).1
  · intro a ha hall
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    refine ⟨i,ht.cell_eq (hx i) hi ?_⟩
    rcases hall _ (mem_range_self i) with hs|hs
    · exact ((AlmostSubset.refl _).inter hs).infinite (ht.cell_infinite (hx i))
    · exact (hs.inter (.refl _)).infinite (ht.cell_infinite hi)

/-- The cofinal branch version of the base tree criterion. -/
def CofinalCriterion : Prop :=
  distributivityNumber = 𝔠 ∧ ∀ T : Rows, IsBase T → ∃ C, IsBranch T C ∧ Cofinal T C

/-- The cardinality version, as in Corral–Rodrigues, Corollary 16(7). -/
def CardinalCriterion : Prop :=
  distributivityNumber = 𝔠 ∧ ∀ T : Rows, IsBase T → ∃ C, IsBranch T C ∧ #C = 𝔠

theorem fa_of_cofinal (h : CofinalCriterion) : ModFinFA (Set ℕ) := by
  intro D hd
  obtain ⟨e⟩ := Cardinal.eq.mp (((mk_ord_toType distributivityNumber).trans h.1).trans
    mk_set_nat.symm)
  obtain ⟨T,ht,hsub⟩ := exists_refining (D ∘ e) (fun i => hd _)
  obtain ⟨C,hc,hcof⟩ := h.2 T ht
  let G := {y : Set ℕ | ∃ x ∈ C, AlmostSubset x y}
  have hit (a : Set ℕ) : ∃ b ∈ D a, b ∈ G := by
    obtain ⟨i,rfl⟩ := e.surjective a
    obtain ⟨j,hij,x,hx,hxc⟩ := hcof i
    have prev : ∃ y ∈ T i, AlmostSubset x y := by
      rcases hij.eq_or_lt with eq|lt
      · subst j
        exact ⟨x,hx,.refl _⟩
      · obtain ⟨y,hy,hxy,_⟩ := ht.earlier i j lt _ hx
        exact ⟨y,hy,hxy⟩
    obtain ⟨y,hy,hxy⟩ := prev
    obtain ⟨_,b,hb,hyb⟩ := hsub i hy
    exact ⟨b,hb,x,hxc,hxy.trans hyb⟩
  obtain ⟨a,_,ha⟩ := hit ∅
  refine ⟨G,⟨⟨a,ha⟩,?_,?_,?_⟩,hit⟩
  · rintro y ⟨x,hx,hxy⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hc.1 hx)
    exact hxy.infinite (ht.cell_infinite hi)
  · rintro y ⟨x,hx,hxy⟩ z hyz
    exact ⟨x,hx,hxy.trans hyz⟩
  · rintro a ⟨x,hx,hxa⟩ b ⟨y,hy,hyb⟩
    rcases hc.2.1 x hx y hy with hxy|hyx
    · exact ⟨y,⟨y,hy,.refl _⟩,hxy.trans hxa,hyb⟩
    · exact ⟨x,⟨x,hx,.refl _⟩,hxa,hyx.trans hyb⟩

theorem fa_iff_cofinal : ModFinFA (Set ℕ) ↔ CofinalCriterion := by
  refine ⟨fun h => ⟨fa_height h,fun _ ht => ?_⟩,fa_of_cofinal⟩
  obtain ⟨C,hc,_,hall⟩ := branch_of_fa h ht
  exact ⟨C,hc,fun i => ⟨i,le_rfl,hall i⟩⟩

theorem fa_iff_cardinal : ModFinFA (Set ℕ) ↔ CardinalCriterion := by
  constructor
  · intro h
    refine ⟨fa_height h,fun _ ht => ?_⟩
    obtain ⟨C,hc,he,_⟩ := branch_of_fa h ht
    exact ⟨C,hc,he⟩
  · intro h
    refine fa_of_cofinal ⟨h.1,fun T ht => ?_⟩
    obtain ⟨C,hc,he⟩ := h.2 T ht
    exact ⟨C,hc,cofinal_of_card ht hc he⟩

end InfinitaryCombinatorics.BaseTree

namespace InfinitaryCombinatorics.TBE.PsiSpace
open Set Cardinal BaseTree

/-- Guzmán–Hrušák–Rodrigues–Todorčević–Tomita, Theorem 2.4 (b) ↔ (c). -/
theorem all_hyperspaces_iff_cofinal :
    (∀ M : Set (Set ℕ), MAD M → Pseudocompact (Exp (PsiSpace M))) ↔ CofinalCriterion :=
  (all_hyperspaces_iff.trans continuum_FA_iff.symm).trans fa_iff_cofinal

/-- Corral–Rodrigues, Corollary 16 (6) ↔ (7). -/
theorem all_hyperspaces_iff_cardinal :
    (∀ M : Set (Set ℕ), MAD M → Pseudocompact (Exp (PsiSpace M))) ↔ CardinalCriterion :=
  (all_hyperspaces_iff.trans continuum_FA_iff.symm).trans fa_iff_cardinal

end InfinitaryCombinatorics.TBE.PsiSpace
