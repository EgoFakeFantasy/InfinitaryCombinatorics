import Mathlib.Data.Set.Countable
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Tactic.Choose
import Mathlib.Topology.GDelta.Basic

/-!
# Components of locally countable finite supports

Join two labels when they occur in a common support. A component is
countable because only countably many labels are available at each step
of a finite path. Every nonempty support belongs to a unique component.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Relation

def IsFσSet {P : Type} [TopologicalSpace P] (U : Set P) : Prop :=
  ∃ C : ℕ → Set P, (∀ n, IsClosed (C n)) ∧ U = ⋃ n, C n

variable {P E : Type}

section ClosedCovers
variable [TopologicalSpace P]

theorem isFσSet_iff_isGδ_compl {U : Set P} : IsFσSet U ↔ IsGδ Uᶜ := by
  constructor
  · rintro ⟨C,hC,rfl⟩
    rw [compl_iUnion]
    exact IsGδ.iInter_of_isOpen fun n => (hC n).isOpen_compl
  · intro h
    obtain ⟨V,hV,he⟩ := h.eq_iInter_nat
    refine ⟨fun n => (V n)ᶜ,fun n => (hV n).isClosed_compl,?_⟩
    rw [← compl_iInter,← he,compl_compl]

theorem IsFσSet.iUnion {ι : Type} [Countable ι] {U : ι → Set P}
    (h : ∀ i, IsFσSet (U i)) : IsFσSet (⋃ i, U i) := by
  rw [isFσSet_iff_isGδ_compl,compl_iUnion]
  exact IsGδ.iInter fun i => isFσSet_iff_isGδ_compl.mp (h i)

/-- A countable bound on the support is a countable union of finite bounds. -/
theorem isFσSet_support_subset (S : P → Set E) (hfin : ∀ p, (S p).Finite)
    (hclosed : ∀ F : Set E, F.Finite → IsFσSet {p | S p ⊆ F})
    {T : Set E} (hT : T.Countable) : IsFσSet {p | S p ⊆ T} := by
  let L := {F : Set E | F.Finite ∧ F ⊆ T}
  have : Countable L := (countable_ofPred_finite_subset hT).to_subtype
  have eq : {p | S p ⊆ T} = ⋃ F : L, {p | S p ⊆ F.val} := by
    ext p
    constructor
    · exact fun h => mem_iUnion.mpr ⟨⟨S p,hfin p,h⟩,Subset.rfl⟩
    · intro h
      obtain ⟨F,hF⟩ := mem_iUnion.mp h
      exact (show S p ⊆ F.val from hF).trans F.property.2
  rw [eq]
  exact IsFσSet.iUnion fun F => hclosed F.val F.property.1

end ClosedCovers

/-- Finite reachability from a fixed point of a locally countable relation. -/
theorem countable_reachable (R : E → E → Prop) (hc : ∀ x, {y | R x y}.Countable) (a : E) :
    {b | ReflTransGen R a b}.Countable := by
  let L : ℕ → Set E := Nat.rec (motive := fun _ => Set E) {a}
    (fun _ s => ⋃ x ∈ s, {y | R x y})
  have count (n : ℕ) : (L n).Countable := by
    induction n with
    | zero => exact countable_singleton a
    | succ n ih => exact ih.biUnion fun x _ => hc x
  refine (countable_iUnion count).mono ?_
  intro b hb
  change ReflTransGen R a b at hb
  induction hb with
  | refl => exact mem_iUnion.mpr ⟨0,rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n,hn⟩ := mem_iUnion.mp ih
    refine mem_iUnion.mpr ⟨n+1,?_⟩
    change c ∈ ⋃ x ∈ L n, {y | R x y}
    exact mem_iUnion₂.mpr ⟨b,hn,hbc⟩

/-- Select one representative of each component. Each fiber is countable,
and co-occurring labels have equal representatives. -/
theorem support_component_labels (S : P → Set E)
    (hcnt : ∀ g : E, (⋃ p ∈ {p | g ∈ S p}, S p).Countable) :
    ∃ r : E → E, (∀ i, {x | r x = i}.Countable) ∧
      ∀ p, ∀ x ∈ S p, ∀ y ∈ S p, r x = r y := by
  let R (x y : E) := y ∈ ⋃ p ∈ {p | x ∈ S p}, S p
  let C (x : E) := {y | ReflTransGen R y x}
  have ne (x : E) : (C x).Nonempty := ⟨x,ReflTransGen.refl⟩
  choose pick hpick using fun t : {s : Set E // s.Nonempty} => t.property
  let r (x : E) := pick ⟨C x,ne x⟩
  have path (x : E) : ReflTransGen R (r x) x := hpick ⟨C x,ne x⟩
  refine ⟨r,fun i => (countable_reachable R hcnt i).mono ?_,?_⟩
  · intro x hx
    change r x = i at hx
    change ReflTransGen R i x
    rw [← hx]
    exact path x
  · intro p x hx y hy
    have hxy : R x y := mem_iUnion₂.mpr ⟨p,hx,hy⟩
    have hyx : R y x := mem_iUnion₂.mpr ⟨p,hy,hx⟩
    have eq : C x = C y := by
      ext z
      exact ⟨fun h => ReflTransGen.tail h hxy,fun h => ReflTransGen.tail h hyx⟩
    exact congrArg pick (Subtype.ext eq)

/-- If the total set of labels is uncountable, there are as many components
as labels, and each component gives one nonempty Fσ fiber. -/
theorem support_components [TopologicalSpace P] (S : P → Set E)
    (hfin : ∀ p, (S p).Finite) (hne : ∀ p, (S p).Nonempty)
    (hcnt : ∀ g : E, (⋃ p ∈ {p | g ∈ S p}, S p).Countable)
    (hclosed : ∀ F : Set E, F.Finite → IsFσSet {p | S p ⊆ F})
    (hu : ¬ (⋃ p, S p).Countable) :
    ∃ I : Set E, #I = #(⋃ p, S p) ∧
      ∃ q : P → I, Function.Surjective q ∧ (∀ i, IsFσSet {p | q p = i}) ∧
        ∃ r : E → E, (∀ i, {x | r x = i}.Countable) ∧
          ∀ p, ∃ x ∈ S p, r x = (q p).val := by
  obtain ⟨r,count,same⟩ := support_component_labels S hcnt
  choose a ha using hne
  let k (p : P) := r (a p)
  let I := range k
  let D (i : E) := {x | r x = i}
  have sub : I ⊆ r '' (⋃ p, S p) := by
    rintro _ ⟨p,rfl⟩
    exact ⟨a p,mem_iUnion.mpr ⟨p,ha p⟩,rfl⟩
  have cover : (⋃ p, S p) ⊆ ⋃ i ∈ I, D i := by
    intro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    exact mem_iUnion₂.mpr ⟨k p,mem_range_self p,same p x hp _ (ha p)⟩
  have inf : I.Infinite := fun hi =>
    hu ((hi.countable.biUnion fun i _ => count i).mono cover)
  have lower : #(⋃ p, S p) ≤ #I := by
    calc
      _ ≤ #(⋃ i ∈ I, D i) := mk_le_mk_of_subset cover
      _ ≤ #I * ⨆ i : I, #(D i.val) := mk_biUnion_le D I
      _ ≤ #I * ℵ₀ := mul_le_mul_right
        (ciSup_le' fun i : I => (count i.val).le_aleph0) _
      _ = #I := mul_aleph0_eq (aleph0_le_mk_iff.mpr inf.to_subtype)
  let q : P → I := fun p => ⟨k p,mem_range_self p⟩
  refine ⟨I,le_antisymm ((mk_le_mk_of_subset sub).trans mk_image_le) lower,q,?_,?_,r,count,fun p => ⟨a p,ha p,rfl⟩⟩
  · rintro ⟨_,p,rfl⟩
    exact ⟨p,rfl⟩
  · intro i
    have eq : {p | q p = i} = {p | S p ⊆ D i.val} := by
      ext p
      constructor
      · intro h x hx
        exact (same p x hx _ (ha p)).trans (congrArg Subtype.val (show q p = i from h))
      · intro h
        exact Subtype.ext (h (ha p))
    rw [eq]
    exact isFσSet_support_subset S hfin hclosed (count i.val)

end InfinitaryCombinatorics.MADTheory
