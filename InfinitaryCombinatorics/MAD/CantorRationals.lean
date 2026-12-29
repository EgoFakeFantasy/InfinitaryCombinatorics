import Mathlib.Order.PiLex
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# A two-sided Cantor embedding gives a copy of the rationals

A first differing bit separates two codes by entire cylinders. Conversely,
when every prefix has codes on both sides of its center, each cylinder
contains an order interval around the center. Thus the transported
lexicographic order has the original topology.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Topology

namespace CantorRationals

private theorem separate {a b : ℕ → Bool} (h : toLex a < toLex b) :
    ∃ n, ∀ u ∈ PiNat.cylinder a n, ∀ v ∈ PiNat.cylinder b n, toLex u < toLex v := by
  obtain ⟨i,eq,lt⟩ := h
  refine ⟨i+1,fun u hu v hv => ⟨i,?_,?_⟩⟩
  · intro j hj
    have l := Nat.lt_succ_of_lt hj
    exact (hu j l).trans ((eq j hj).trans (hv j l).symm)
  · exact (hu i (Nat.lt_succ_self _)).trans_lt
      (lt.trans_eq (hv i (Nat.lt_succ_self _)).symm)

private theorem between {a b c : ℕ → Bool} {n : ℕ}
    (same : ∀ i < n, a i = c i) (lo : toLex a < toLex b) (hi : toLex b < toLex c) :
    ∀ i < n, b i = a i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hin
    have prev (j : ℕ) (hj : j < i) : b j = a j := ih j hj (hj.trans hin)
    have left : a i ≤ b i := Pi.apply_le_of_toLex lo.le (fun j hj => (prev j hj).symm)
    have right : b i ≤ c i := Pi.apply_le_of_toLex hi.le
      (fun j hj => (prev j hj).trans (same j (hj.trans hin)))
    exact le_antisymm (right.trans_eq (same i hin).symm) left

private theorem order_topology {Y : Type} [TopologicalSpace Y] [LinearOrder Y]
    (rays : ∀ y : Y, IsOpen (Ioi y) ∧ IsOpen (Iio y))
    (base : ∀ V : Set Y, IsOpen V → ∀ y ∈ V, ∃ a b, y ∈ Ioo a b ∧ Ioo a b ⊆ V) :
    OrderTopology Y := by
  constructor
  apply le_antisymm
  · apply le_generateFrom
    rintro _ ⟨y,rfl | rfl⟩
    · exact (rays y).1
    exact (rays y).2
  intro V hv
  have around := base V hv
  let _ := Preorder.topology Y
  have : OrderTopology Y := ⟨rfl⟩
  apply isOpen_iff_forall_mem_open.mpr
  intro y hy
  obtain ⟨a,b,mid,sub⟩ := around y hy
  exact ⟨Ioo a b,sub,isOpen_Ioo,mid⟩

end CantorRationals

/-- An order with points on both sides in every prefix neighborhood is
dense and has no endpoints. Cantor's order isomorphism then gives a homeomorphism. -/
theorem homeomorph_rat_of_oriented {X : Type} [TopologicalSpace X] [Countable X] [Nonempty X]
    {g : X → ℕ → Bool} (e : IsEmbedding g)
    (both : ∀ (x : X) (n : ℕ),
      (∃ y : X, (∀ i < n, g x i = g y i) ∧ toLex (g y) < toLex (g x)) ∧
      (∃ y : X, (∀ i < n, g x i = g y i) ∧ toLex (g x) < toLex (g y))) :
    Nonempty (X ≃ₜ ℚ) := by
  let _ : LinearOrder X := LinearOrder.lift' (fun x => toLex (g x))
    (fun _ _ eq => e.injective (toLex_inj.mp eq))
  have : NoMinOrder X := by
    constructor
    intro x
    obtain ⟨y,_,lt⟩ := (both x 0).1
    exact ⟨y,lt⟩
  have : NoMaxOrder X := by
    constructor
    intro x
    obtain ⟨y,_,lt⟩ := (both x 0).2
    exact ⟨y,lt⟩
  have : DenselyOrdered X := by
    constructor
    intro x y h
    obtain ⟨n,sep⟩ := CantorRationals.separate (show toLex (g x) < toLex (g y) from h)
    obtain ⟨z,same,lt⟩ := (both x n).2
    exact ⟨z,lt,sep (g z) (fun i hi => (same i hi).symm) (g y) (PiNat.self_mem_cylinder _ _)⟩
  have : OrderTopology X := by
    apply CantorRationals.order_topology
    · intro a
      constructor
      · apply isOpen_iff_forall_mem_open.mpr
        intro x hx
        obtain ⟨n,sep⟩ := CantorRationals.separate (show toLex (g a) < toLex (g x) from hx)
        refine ⟨g ⁻¹' PiNat.cylinder (g x) n,?_,(PiNat.isOpen_cylinder _ _ _).preimage e.continuous,
          PiNat.self_mem_cylinder _ _⟩
        exact fun y hy => sep (g a) (PiNat.self_mem_cylinder _ _) (g y) hy
      · apply isOpen_iff_forall_mem_open.mpr
        intro x hx
        obtain ⟨n,sep⟩ := CantorRationals.separate (show toLex (g x) < toLex (g a) from hx)
        refine ⟨g ⁻¹' PiNat.cylinder (g x) n,?_,(PiNat.isOpen_cylinder _ _ _).preimage e.continuous,
          PiNat.self_mem_cylinder _ _⟩
        exact fun y hy => sep (g y) hy (g a) (PiNat.self_mem_cylinder _ _)
    intro V hv x hx
    obtain ⟨W,hw,rfl⟩ := e.toIsInducing.isOpen_iff.mp hv
    obtain ⟨_,⟨u,n,rfl⟩,hu,sub⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open
        (show g x ∈ W from hx) hw
    obtain ⟨⟨a,ha,ax⟩,⟨b,hb,xb⟩⟩ := both x n
    refine ⟨a,b,⟨ax,xb⟩,?_⟩
    intro y hy
    have same (i : ℕ) (hi : i < n) : g a i = g b i := (ha i hi).symm.trans (hb i hi)
    have mid := CantorRationals.between (b := g y) same hy.1 hy.2
    exact sub (show g y ∈ PiNat.cylinder u n from fun i hi =>
      (mid i hi).trans ((ha i hi).symm.trans (hu i hi)))
  obtain ⟨f⟩ := Order.iso_of_countable_dense (α := X) (β := ℚ)
  exact ⟨f.toHomeomorph⟩

end InfinitaryCombinatorics.MADTheory
