import InfinitaryCombinatorics.Principles.CofinalitySplitting
import InfinitaryCombinatorics.Filters.DisjointPositive

/-!
# Splitting positive sets by a common coordinate of short rows

For a normal ideal containing the bounded sets, cofinally many values
of one coordinate have positive fibres. On a regular cardinal, relabel
these values to partition the original domain without discarding rows.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal PCF
universe u

/-- A partition of the whole prescribed domain into positive cells. -/
def PositivePartition {X : Type u} (J : SetIdeal X) (S : Set X) (p : X → Set X) : Prop :=
  (∀ x, Positive J (p x)) ∧ Pairwise (fun x y => Disjoint (p x) (p y)) ∧ ⋃ x, p x = S

theorem PositivePartition.quotient_card {X : Type u} {J : SetIdeal X} {S : Set X}
    {p : X → Set X} (hp : PositivePartition J S p) :
    #(Filter.Germ (dual J) Prop) = 2 ^ #X :=
  quotient_card_of_disjoint hp.1 hp.2.1

section
variable {X K : Type u} [LinearOrder X] {J : SetIdeal X}

/-- The union of a short family is contained in its diagonal union
together with a bounded initial segment. -/
theorem Normal.completeBelow_cof (hn : Normal J) (bounded : ∀ a, J.Small (· ∈ Iic a)) :
    CompleteBelow J (Order.cof X) := by
  classical
  intro I hi A small
  obtain ⟨e⟩ := (show Nonempty (I ↪ X) from hi.le.trans (Order.cof_le_cardinalMk _))
  have bound : BddAbove (range e) :=
    BddAbove.of_not_isCofinal fun h => hi.not_ge ((Order.cof_le h).trans mk_range_le)
  obtain ⟨a,ha⟩ := bound
  let G : X → Set X := Function.extend e A (fun _ => ∅)
  have at_e (i : I) : G (e i) = A i := e.injective.extend_apply _ _ _
  have sm (x : X) : J.Small (· ∈ G x) := by
    by_cases hx : x ∈ range e
    · obtain ⟨i,rfl⟩ := hx
      rw [at_e]
      exact small i
    rw [show G x = ∅ from Function.extend_apply' _ _ _ hx]
    exact J.empty_small
  apply J.subset_small (J.union_small (bounded a) (hn G sm))
  intro δ hδ
  rcases le_or_gt δ a with early | late
  · exact Or.inl early
  obtain ⟨i,hi⟩ := mem_iUnion.mp hδ
  refine Or.inr ⟨e i,(ha (mem_range_self i)).trans_lt late,?_⟩
  rwa [at_e]

/-- The positive-fibre form of the bounded-cofinality splitting argument.
Only cofinality of the entries below each row index is used. -/
theorem Normal.cofinal_positive_fibers (hn : Normal J)
    (bounded : ∀ a, J.Small (· ∈ Iic a)) {S : Set X} (hs : Positive J S)
    (short : #K < Order.cof X) (f : X → K → X)
    (cross : ∀ δ ∈ S, ∀ a < δ, ∃ k, a ≤ f δ k ∧ f δ k < δ) :
    ∃ k, IsCofinal {b | Positive J {δ ∈ S | f δ k = b}} := by
  let A (k : K) := {b | Positive J {δ ∈ S | f δ k = b}}
  suffices IsCofinal (⋃ k, A k) from isCofinal_of_isCofinal_iUnion this short
  intro a
  let U (k : K) := {δ ∈ S | a ≤ f δ k ∧ f δ k < δ}
  have found : ∃ k, Positive J (U k) := by
    by_contra bad
    have sm (k : K) : J.Small (· ∈ U k) := by_contra fun h => bad ⟨k,h⟩
    apply hs
    apply J.subset_small (J.union_small (bounded a) (hn.completeBelow_cof bounded short U sm))
    intro δ hδ
    rcases le_or_gt δ a with early | late
    · exact Or.inl early
    obtain ⟨k,hk⟩ := cross δ hδ a late
    exact Or.inr (mem_iUnion.mpr ⟨k,hδ,hk⟩)
  obtain ⟨k,hk⟩ := found
  obtain ⟨b,hb⟩ := pressing_down J hn hk (f := fun δ => f δ k) (fun _ h => h.2.2)
  have good : b ∈ A k := fun small =>
    hb (J.subset_small small fun _ h => ⟨h.1.1,h.2⟩)
  obtain ⟨δ,hδ,_⟩ := (positive_iff_meets J _).mp hb Set.univ Filter.univ_mem
  exact ⟨b,mem_iUnion_of_mem k good,hδ.1.2.1.trans_eq hδ.2⟩

end

/-- On a regular cardinal the positive fibres of a single coordinate
supply a full partition. Each cell contains its own positive fibre of
the original coordinate, before relabelling. -/
theorem Normal.split_short_rows {τ : Cardinal.{u}} {K : Type u}
    {J : SetIdeal (Point τ)} (hn : Normal J) (ht : τ.IsRegular)
    (bounded : ∀ a, J.Small (· ∈ Iic a)) {S : Set (Point τ)} (hs : Positive J S)
    (short : #K < τ) (f : Point τ → K → Point τ)
    (cross : ∀ δ ∈ S, ∀ a < δ, ∃ k, a ≤ f δ k ∧ f δ k < δ) :
    ∃ (k : K) (e : Point τ ↪ Point τ) (label : Point τ → Point τ),
      Function.LeftInverse label e ∧
      (∀ i, Positive J {δ ∈ S | f δ k = e i}) ∧
      PositivePartition J S (fun i => {δ ∈ S | label (f δ k) = i}) := by
  classical
  have co : Order.cof (Point τ) = τ := (Ordinal.cof_toType _).trans ht.cof_ord
  obtain ⟨k,hk⟩ := hn.cofinal_positive_fibers bounded hs (short.trans_eq co.symm) f cross
  let B := {b | Positive J {δ ∈ S | f δ k = b}}
  obtain ⟨u⟩ := (show Nonempty (Point τ ↪ B) from
    (mk_ord_toType τ).le.trans (co.symm.le.trans (Order.cof_le hk)))
  let e : Point τ ↪ Point τ := ⟨fun i => (u i).val,Subtype.val_injective.comp u.injective⟩
  let label : Point τ → Point τ := Function.extend e id id
  have left : Function.LeftInverse label e := fun i => e.injective.extend_apply _ _ _
  have raw (i) : Positive J {δ ∈ S | f δ k = e i} := (u i).property
  refine ⟨k,e,label,left,raw,?_⟩
  refine ⟨fun i small => raw i (J.subset_small small ?_),?_,?_⟩
  · exact fun _ h => ⟨h.1,(congrArg label h.2).trans (left i)⟩
  · intro i j ne
    exact disjoint_left.mpr fun _ hi hj => ne (hi.2.symm.trans hj.2)
  ext δ
  rw [mem_iUnion]
  exact ⟨fun ⟨_,hδ⟩ => hδ.1,fun h => ⟨label (f δ k),h,rfl⟩⟩

end InfinitaryCombinatorics.SetIdeal
