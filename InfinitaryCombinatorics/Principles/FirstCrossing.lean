import InfinitaryCombinatorics.Principles.IdealRowSplitting
import InfinitaryCombinatorics.Foundations.Representatives

/-!
# Disjoint refinements by first crossings

For each ideal choose the first column with cofinally many positive
fibres. All earlier columns have bounded positive fibres. Above a
common bound it is the first crossing value, rather than its column,
that distinguishes the fibres simultaneously for all the ideals.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal PCF
universe u
variable {X K : Type u} [LinearOrder X] [LinearOrder K]

/-- Columns outside the interval below the row are ignored. -/
def FirstCrossing (f : K → X) (δ a b : X) : Prop :=
  a ≤ b ∧ b < δ ∧ ∃ k, f k = b ∧ ∀ l < k, a ≤ f l → δ ≤ f l

theorem FirstCrossing.unique {f : K → X} {δ a b c : X}
    (hb : FirstCrossing f δ a b) (hc : FirstCrossing f δ a c) : b = c := by
  obtain ⟨ab,bd,k,rfl,first⟩ := hb
  obtain ⟨ac,cd,l,rfl,prior⟩ := hc
  rcases lt_trichotomy k l with lt | eq | gt
  · exact (bd.not_ge (prior k lt ab)).elim
  · exact congrArg f eq
  exact (cd.not_ge (first l gt ac)).elim

variable [WellFoundedLT K]

/-- Above some threshold, every first-crossing map has cofinally
many positive fibres. The matrix need not have monotone rows. -/
theorem Normal.first_crossing_fibers {J : SetIdeal X} (hn : Normal J)
    (bounded : ∀ a, J.Small (· ∈ Iic a)) {S : Set X} (pos : Positive J S)
    (short : #K < Order.cof X) (f : X → K → X)
    (cross : ∀ δ ∈ S, ∀ a < δ, ∃ k, a ≤ f δ k ∧ f δ k < δ) :
    ∃ a₀, ∀ a ≥ a₀, IsCofinal {b | Positive J {δ ∈ S | FirstCrossing (f δ) δ a b}} := by
  let A (k : K) := {b | Positive J {δ ∈ S | f δ k = b}}
  obtain ⟨k,co,least⟩ := wellFounded_lt.has_min {k | IsCofinal (A k)}
    (hn.cofinal_positive_fibers bounded pos short f cross)
  have few : #(Iio k) < Order.cof X := (mk_set_le _).trans_lt short
  have early : ¬ IsCofinal (⋃ l : Iio k, A l.val) := by
    intro h
    obtain ⟨l,hl⟩ := isCofinal_of_isCofinal_iUnion h few
    exact least l.val hl l.property
  obtain ⟨a₀,below⟩ := not_isCofinal_iff.mp early
  refine ⟨a₀,fun a ha x => ?_⟩
  let U (l : Iio k) := {δ ∈ S | a ≤ f δ l.val ∧ f δ l.val < δ}
  have small (l : Iio k) : J.Small (· ∈ U l) := by
    by_contra bad
    have p : Positive J (U l) := bad
    obtain ⟨v,hv⟩ := pressing_down J hn p (f := fun δ => f δ l.val) (fun _ h => h.2.2)
    have live : v ∈ A l.val :=
      fun h => hv (J.subset_small h fun _ m => ⟨m.1.1,m.2⟩)
    obtain ⟨δ,⟨hd,eq⟩,_⟩ := (positive_iff_meets J _).mp hv univ Filter.univ_mem
    exact (below v (mem_iUnion.mpr ⟨l,live⟩)).not_ge (ha.trans (hd.2.1.trans_eq eq))
  obtain ⟨b,hb,le⟩ := co (max a x)
  refine ⟨b,?_,(le_max_right _ _).trans le⟩
  intro bad
  apply hb
  apply J.subset_small (J.union_small (bounded b)
    (J.union_small (hn.completeBelow_cof bounded few U small) bad))
  rintro δ ⟨hδ,eq⟩
  rcases le_or_gt δ b with lo | hi
  · exact Or.inl lo
  by_cases hit : δ ∈ ⋃ l, U l
  · exact Or.inr (Or.inl hit)
  refine Or.inr (Or.inr ⟨hδ,(le_max_left _ _).trans le,hi,k,eq,?_⟩)
  intro l lt good
  exact le_of_not_gt fun lower => hit (mem_iUnion.mpr ⟨⟨l,lt⟩,hδ,good,lower⟩)

variable {τ : Cardinal.{u}} {ι : Type u}

/-- The domains may overlap, and the normal ideals may differ. All
refinements come from one threshold and mutually distinct crossing
values. Each original domain receives τ positive pieces. -/
theorem disjoint_crossing_refinement (ht : τ.IsRegular) (few : #ι < τ)
    (short : #K < τ) (J : ι → SetIdeal (Point τ)) (normal : ∀ i, Normal (J i))
    (bounded : ∀ i a, (J i).Small (· ∈ Iic a)) (S : ι → Set (Point τ))
    (pos : ∀ i, Positive (J i) (S i)) (f : Point τ → K → Point τ)
    (cross : ∀ i, ∀ δ ∈ S i, ∀ a < δ, ∃ k, a ≤ f δ k ∧ f δ k < δ) :
    ∃ p : ι × Point τ → Set (Point τ),
      (∀ r, p r ⊆ S r.1) ∧ Pairwise (fun r t => Disjoint (p r) (p t)) ∧
      (∀ r : ι × Point τ, Positive (J r.1) (p r)) ∧
      ∃ (a : Point τ) (e : ι × Point τ ↪ Point τ),
        (∀ r, a < e r ∧ r.2 < e r) ∧
        ∀ r, p r = {δ ∈ S r.1 | FirstCrossing (f δ) δ a (e r)} := by
  let := Cardinal.noMaxOrder ht.aleph0_le
  have cf : Order.cof (Point τ) = τ := (Ordinal.cof_toType _).trans ht.cof_ord
  choose start good using fun i => (normal i).first_crossing_fibers
    (bounded i) (pos i) (short.trans_eq cf.symm) f (cross i)
  obtain ⟨a,high⟩ := not_isCofinal_iff.mp (show ¬ IsCofinal (range start) from
    fun h => few.not_ge (cf.ge.trans ((Order.cof_le h).trans mk_range_le)))
  let A (r : ι × Point τ) :=
    {b | (a < b ∧ r.2 < b) ∧ Positive (J r.1) {δ ∈ S r.1 | FirstCrossing (f δ) δ a b}}
  have size : #(ι × Point τ) ≤ τ := by
    simp only [mk_prod,Cardinal.lift_id,mk_ord_toType]
    exact mul_le_of_le ht.aleph0_le few.le le_rfl
  have co (r : ι × Point τ) : IsCofinal (A r) := by
    intro x
    obtain ⟨y,hy⟩ := exists_gt (max a r.2)
    obtain ⟨b,hb,le⟩ := good r.1 a (high _ (mem_range_self r.1)).le (max x y)
    have big := hy.trans_le ((le_max_right x y).trans le)
    exact ⟨b,⟨⟨(le_max_left _ _).trans_lt big,(le_max_right _ _).trans_lt big⟩,hb⟩,
      (le_max_left _ _).trans le⟩
  have enough (r : ι × Point τ) : #(ι × Point τ) ≤ #(A r) :=
    size.trans (cf.ge.trans (Order.cof_le (co r)))
  obtain ⟨e,inj,live⟩ := distinct_representatives A enough
  refine ⟨fun r => {δ ∈ S r.1 | FirstCrossing (f δ) δ a (e r)},
    fun _ _ h => h.1,?_,fun r => (live r).2,a,⟨e,inj⟩,fun r => (live r).1,fun _ => rfl⟩
  intro r t ne
  exact disjoint_left.mpr fun _ h k => ne (inj (h.2.unique k.2))

end InfinitaryCombinatorics.SetIdeal
