import Formalizations.UniversalNull.SideStabilization
import Formalizations.UniversalNull.WideCardinal
import Formalizations.UniversalNull.ProductMeasures
import Formalizations.UniversalNull.GuardPositive

/-! # Collapse the sizes of the two index sets -/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
universe u
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

/-! The two collapses use partial bijections ordered by extension.
A bound on the number of pairs gives closure under unions of chains
of the same size. -/
section
variable {I J L : Type} {m : Cardinal.{0}}

structure PartialMatching (m : Cardinal.{0}) (I J : Type) where
  graph : Set (I × J)
  size : #graph ≤ m
  pairs : ∀ p ∈ graph, ∀ q ∈ graph, p.1 = q.1 ↔ p.2 = q.2

instance : Preorder (PartialMatching m I J) :=
  Preorder.lift fun p => OrderDual.toDual p.graph

instance : Nonempty (PartialMatching m I J) :=
  ⟨⟨∅,by simp,fun _ h => h.elim⟩⟩

theorem PartialMatching.ext_graph : Function.Injective
    (PartialMatching.graph (m := m) (I := I) (J := J)) := by
  rintro ⟨p,h,t⟩ ⟨q,k,u⟩ e
  change p = q at e
  subst q
  rfl

theorem PartialMatching.chain (h : ℵ₀ ≤ m) : ChainBounds (PartialMatching m I J) m := by
  intro A _ n w d
  let G := ⋃ i, (w i).graph
  have k : #G ≤ m :=
    (mk_iUnion_le fun i => (w i).graph).trans
      ((mul_le_mul' n (ciSup_le' fun i => (w i).size)).trans_eq (Cardinal.mul_eq_self h))
  have u : ∀ p ∈ G, ∀ q ∈ G, p.1 = q.1 ↔ p.2 = q.2 := by
    intro p a q b
    obtain ⟨i,l⟩ := mem_iUnion.mp a
    obtain ⟨j,o⟩ := mem_iUnion.mp b
    have x : (w i).graph ⊆ (w (max i j)).graph := d (le_max_left _ _)
    have y : (w j).graph ⊆ (w (max i j)).graph := d (le_max_right _ _)
    exact (w _).pairs _ (x l) _ (y o)
  exact ⟨⟨G,k,u⟩,fun i => subset_iUnion (fun j => (w j).graph) i⟩

theorem PartialMatching.fresh {A B : Type} {G : Set A}
    (n : #G ≤ m) (k : m < #B) (f : A → B) : ∃ b, ∀ a ∈ G, f a ≠ b := by
  by_contra! e
  have eq : f '' G = Set.univ := eq_univ_of_forall (fun b => e b)
  have s := (show #(f '' G) ≤ #G from mk_image_le).trans n
  rw [eq,mk_univ] at s
  exact k.not_ge s

end

/-! Both the domain and the range requirements are dense. Each
individual extension uses only one extra pair. -/
section
variable {I J L : Type} {m : Cardinal.{0}}

variable (p : PartialMatching m I J)

theorem PartialMatching.extend (h : ℵ₀ ≤ m) (i : I) (j : J)
    (a : ∀ x ∈ p.graph, x.1 ≠ i) (b : ∀ x ∈ p.graph, x.2 ≠ j) :
    ∃ q ≤ p, (i,j) ∈ q.graph := by
  have k : #(insert (i,j) p.graph : Set (I × J)) ≤ m :=
    mk_insert_le.trans ((add_le_add p.size (one_le_aleph0.trans h)).trans_eq
      (Cardinal.add_eq_self h))
  have d : ∀ x ∈ insert (i,j) p.graph, ∀ y ∈ insert (i,j) p.graph,
      x.1 = y.1 ↔ x.2 = y.2 := by
    rintro x (rfl|u) y (rfl|v)
    · exact iff_of_true rfl rfl
    · exact iff_of_false (a _ v).symm (b _ v).symm
    · exact iff_of_false (a _ u) (b _ u)
    exact p.pairs x u y v
  exact ⟨⟨_,k,d⟩,subset_insert _ _,mem_insert _ _⟩

theorem PartialMatching.domain (h : ℵ₀ ≤ m) (n : m < #J) (i : I) :
    ∃ q ≤ p, ∃ j, (i,j) ∈ q.graph := by
  by_cases b : ∃ j, (i,j) ∈ p.graph
  · exact ⟨p,le_rfl,b⟩
  obtain ⟨j,z⟩ := PartialMatching.fresh p.size n Prod.snd
  obtain ⟨q,d,k⟩ := p.extend h i j (by
    rintro ⟨u,v⟩ a e
    change u = i at e
    subst u
    exact b ⟨v,a⟩) z
  exact ⟨q,d,j,k⟩

theorem PartialMatching.range_dense (h : ℵ₀ ≤ m) (n : m < #I) (j : J) :
    ∃ q ≤ p, ∃ i, (i,j) ∈ q.graph := by
  by_cases b : ∃ i, (i,j) ∈ p.graph
  · exact ⟨p,le_rfl,b⟩
  obtain ⟨i,z⟩ := PartialMatching.fresh p.size n Prod.fst
  obtain ⟨q,d,k⟩ := p.extend h i j z (by
    rintro ⟨u,v⟩ a e
    change v = j at e
    subst v
    exact b ⟨u,a⟩)
  exact ⟨q,d,i,k⟩

end

/-! Count the two side orders in the initial universe. The big
order has size at most the ground power of the continuum. The small
one has size at most the ground continuum. -/
section
variable {I J L : Type} {m : Cardinal.{0}}

theorem PartialMatching.bound {κ : Cardinal.{0}} (a : 𝔠 ≤ κ) (x : #I ≤ κ) (y : #J ≤ κ)
    (n : #L = m) (h : ℵ₀ ≤ m) (k : κ ^ m ≤ κ) :
    #(PartialMatching m I J) ≤ κ := by
  classical
  have aux (p : PartialMatching m I J) : #(Option p.graph) ≤ #L := by
    rw [n,mk_option]
    exact (add_le_add p.size (one_le_aleph0.trans h)).trans_eq (Cardinal.add_eq_self h)
  choose g e using fun p => onto_indices (aux p)
  let f (p : PartialMatching m I J) := fun i => (g p i).map Subtype.val
  have read (p : PartialMatching m I J) (b : I × J) : b ∈ p.graph ↔ some b ∈ range (f p) := by
    constructor
    · intro l
      obtain ⟨i,u⟩ := e p (some ⟨b,l⟩)
      exact ⟨i,by unfold f; rw [u]; rfl⟩
    rintro ⟨i,w⟩
    unfold f at w
    cases z : g p i with
    | none => simp [z] at w
    | some v =>
      have eq : v.val = b := by simpa only [z,Option.map_some,Option.some.injEq] using w
      exact eq ▸ v.property
  have inj : Function.Injective f := by
    intro p q v
    exact PartialMatching.ext_graph (Set.ext fun b => (read p b).trans
      (by rw [v]; exact (read q b).symm))
  apply (mk_le_of_injective inj).trans
  rw [mk_arrow,lift_id,lift_id,n]
  exact (power_le_power_right (bounded_option a (bounded_prod a x y))).trans k

abbrev FirstIndex := (ℵ₁ : Cardinal.{0}).out
abbrev SmallSide := PartialMatching ℵ₀ (Set ℕ) FirstIndex
abbrev LargeSide := PartialMatching 𝔠 CoverIndex GuardIndex

theorem first_count : #FirstIndex = ℵ₁ := Cardinal.mk_out _

theorem small_side_size : #SmallSide ≤ 𝔠 :=
  PartialMatching.bound le_rfl mk_set_nat.le (first_count.trans_le aleph_one_le_continuum)
    mk_nat le_rfl continuum_power_aleph0.le

theorem guard_le_cover : #GuardIndex ≤ #CoverIndex := by
  rw [guard_count,cover_size]
  exact Order.succ_le_of_lt ((smallBound_big fairLaw).trans_lt (Cardinal.cantor _))

theorem large_side_size : #LargeSide ≤ #CoverIndex := by
  apply PartialMatching.bound ((small_wide fairLaw).big.trans_eq cover_size.symm)
    le_rfl guard_le_cover mk_set_nat aleph0_le_continuum
  rw [cover_size]
  exact (small_wide fairLaw).power

end

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
