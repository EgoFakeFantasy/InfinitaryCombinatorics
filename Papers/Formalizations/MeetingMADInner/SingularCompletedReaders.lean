import Formalizations.MeetingMADInner.RelativeBlockReaders
import Formalizations.MeetingMADInner.SquareLimitReaders

/-! # Countably graded completed singular planks

Complements of the limit-root construction: each completed plank of
countable-cofinality cardinal κ is covered by countably many actual
smaller initial sections and the corresponding graded earlier sets.
A dedicated depth/subrole channel in each section realizes all readers.
-/
namespace Formalizations.MeetingMADInner
open Set Cardinal Ordinal
open InfinitaryCombinatorics InfinitaryCombinatorics.MADTheory
open InfinitaryCombinatorics.MADTheory.ShelahPlate
open InfinitaryCombinatorics.Invariants InfinitaryCombinatorics.PCF
open InfinitaryCombinatorics.DoddJensen

variable {κ : Cardinal.{0}} {Y : Set SIndex} {P : Planks Y κ}

/-- The literal initial segment up to the requested initial ordinal. -/
noncomputable def InitialCut (Q : Set SIndex) (ρ : Cardinal.{0}) : Set SIndex :=
  {z | ∃ hz : z ∈ Q, typein LT.lt (⟨z,hz⟩ : Q) < ρ.ord}

theorem initialCut_subset (Q : Set SIndex) (ρ : Cardinal.{0}) : InitialCut Q ρ ⊆ Q :=
  fun _ h => h.choose

theorem initialCut_down (Q : Set SIndex) (ρ : Cardinal.{0}) {x y : SIndex}
    (hy : y ∈ InitialCut Q ρ) (hx : x ∈ Q) (hxy : x ≤ y) : x ∈ InitialCut Q ρ := by
  rcases hxy.eq_or_lt with eq | lt
  · exact eq ▸ hy
  · obtain ⟨hyQ,hyord⟩ := hy
    exact ⟨hx,((typein_lt_typein LT.lt).mpr (show (⟨x,hx⟩ : Q) < ⟨y,hyQ⟩ from lt)).trans hyord⟩

/-- A compatible notion of physical convexity; definitionally the same
predicate as the global scheduler's TimeConvex. -/
def ReaderTimeConvex (Q : Set SIndex) : Prop :=
  ∀ x ∈ Q, ∀ z ∈ Q, ∀ y, x ≤ y → y ≤ z → y ∈ Q

theorem initialCut_convex {Q : Set SIndex} (hQ : ReaderTimeConvex Q) (ρ : Cardinal.{0}) :
    ReaderTimeConvex (InitialCut Q ρ) := by
  intro x hx z hz y hxy hyz
  exact initialCut_down Q ρ hz
    (hQ x (initialCut_subset Q ρ hx) z (initialCut_subset Q ρ hz) y hxy hyz) hyz

/-- The cut is an actual initial order of the specified cardinal. -/
theorem initialCut_order {Q : Set SIndex} {ρ : Cardinal.{0}}
    (hρ : ρ ≤ #Q) : InitialOrder (InitialCut Q ρ) ρ := by
  have ht : ρ.ord ≤ typeLT Q := (ord_le_ord.mpr hρ).trans (ord_le_type (α := Q) LT.lt)
  have hupper : #(InitialCut Q ρ) ≤ ρ := by
    have hi : #(InitialCut Q ρ) ≤ #ρ.ord.ToType := by
      apply mk_le_of_injective (f := fun z : InitialCut Q ρ =>
        Ordinal.ToType.mk ⟨typein LT.lt (⟨z.val,z.property.choose⟩ : Q),z.property.choose_spec⟩)
      intro a b h
      apply Subtype.ext
      exact congrArg (fun q : Q => q.val) (typein_injective ((· < ·) : Q → Q → Prop)
        (congrArg Subtype.val (Ordinal.ToType.mk.injective h)))
    exact hi.trans_eq (mk_ord_toType _)
  have hlo : ρ ≤ #(InitialCut Q ρ) := by
    have get (a : ρ.ord.ToType) : ∃ q : Q, typein LT.lt q = typein LT.lt a :=
      typein_surj LT.lt ((typein_lt_type LT.lt a).trans_le ((type_toType _).trans_le ht))
    choose q hq using get
    have hm (a : ρ.ord.ToType) : (q a).val ∈ InitialCut Q ρ :=
      ⟨(q a).property,(hq a).trans_lt ((typein_lt_type LT.lt a).trans_eq (type_toType _))⟩
    have hi : #ρ.ord.ToType ≤ #(InitialCut Q ρ) := by
      apply mk_le_of_injective (f := fun a => (⟨(q a).val,hm a⟩ : InitialCut Q ρ))
      intro a b e
      apply typein_injective LT.lt
      have eq : q a = q b := Subtype.ext (congrArg (fun z : InitialCut Q ρ => z.val) e)
      rw [← hq a,← hq b,eq]
    exact (mk_ord_toType ρ).symm.le.trans hi
  refine ⟨le_antisymm hupper hlo,?_⟩
  intro z hz
  obtain ⟨hzQ,hzord⟩ := hz
  let q : Q := ⟨z,hzQ⟩
  have sub : #(InitialCut Q ρ ∩ Iio z : Set SIndex) ≤ #(Iio q) :=
    mk_le_of_injective (f := fun a =>
      (⟨⟨a.val,(initialCut_subset Q ρ a.property.1)⟩,a.property.2⟩ : Iio q))
      (fun _ _ h => Subtype.ext (congrArg (fun a : Iio q => a.val.val) h))
  exact sub.trans_lt (lt_ord.mp hzord)

/-- Countably many cofinal cardinal cuts exhaust the singular slab. -/
theorem singular_slab_cuts_cover (P : Planks Y κ) (I : RootIndex P)
    (L : ReaderLevels κ) (x : LocalIndex κ) :
    (⋃ n, InitialCut (P.slab (I.point x).val) (L.val n)) = P.slab (I.point x).val := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    exact initialCut_subset _ _ hn
  · intro z hz
    let q : P.slab (I.point x).val := ⟨z,hz⟩
    have hlt := (typein_lt_type LT.lt q).trans_eq (initialOrder_type (P.full _ (I.point x).property))
    obtain ⟨n,hn⟩ := L.cofinal _ (lt_ord.mp hlt)
    exact mem_iUnion.mpr ⟨n,⟨hz,lt_ord.mpr hn⟩⟩

variable (I : RootIndex P) (L : ReaderLevels κ) (G : GradedSeeds I L)

noncomputable def singularCompletedCoords (x : LocalIndex κ) (n : ℕ) : Set SIndex :=
  G.seed x n ∪ InitialCut (P.slab (I.point x).val) (L.val n)

theorem singularCompletedCoords_union (x : LocalIndex κ) :
    (⋃ n, singularCompletedCoords I L G x n) = RelativeBlockPrefix P (I.point x) := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    rcases hn with hn | hn
    · exact Or.inl (G.below x n hn)
    · exact Or.inr (initialCut_subset _ _ hn)
  · intro z hz
    rcases hz with hz | hz
    · obtain ⟨n,hn⟩ := G.cover x z hz.1 hz.2
      exact mem_iUnion.mpr ⟨n,Or.inl hn⟩
    · rw [← singular_slab_cuts_cover P I L x] at hz
      obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      exact mem_iUnion.mpr ⟨n,Or.inr hn⟩

/-- An actual reader for the n-th smaller completed-plank section. Its
separately reserved channel can come directly from the global depth-role
channel localization theorem. -/
theorem singularCompletedReader (no : ¬ HasInnerMeasurable.{0})
    (x : LocalIndex κ) (n : ℕ) {A : Set SIndex}
    (hA : A ⊆ InitialCut (P.slab (I.point x).val) (L.val n)) (hAc : #A = L.val n) :
    Nonempty (BlockReaderData (singularCompletedCoords I L G x n) A) := by
  let Q := InitialCut (P.slab (I.point x).val) (L.val n)
  have hQord : InitialOrder Q (L.val n) := initialCut_order
    ((L.below n).le.trans_eq (P.full _ (I.point x).property).1.symm)
  exact sectionReader_of_noInnerMeasurable no (L.large n) (L.cof n) (I.point x).val
    (G.seed x n) Q A ((G.below x n).trans inter_subset_right) (G.card x n)
    (fun z hz => P.ge _ (I.point x).property z (initialCut_subset _ _ hz)) hQord hA hAc

end Formalizations.MeetingMADInner

#print axioms Formalizations.MeetingMADInner.initialCut_convex
#print axioms Formalizations.MeetingMADInner.initialCut_order
#print axioms Formalizations.MeetingMADInner.singular_slab_cuts_cover
#print axioms Formalizations.MeetingMADInner.singularCompletedCoords_union
#print axioms Formalizations.MeetingMADInner.singularCompletedReader