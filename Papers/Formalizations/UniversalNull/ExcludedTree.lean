import Formalizations.UniversalNull.BudgetSum

/-! A compact tree avoiding a specified level of each hull. The
description in terms of finite cylinders is stable under every
complete map, including those introduced by a later insertion. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
open Relative
variable {i : CompleteLatticeHom M N} {H : ℕ → ℕ → N}


variable {μ : Measure Bits} {b : WindowBound M} {x : Point M}

variable {J : Type*} [Countable J] {e : J → ℕ}

variable (V : J → NullHull 0 M) (l : J → ℕ)

def refusedCylinders (J : Type*) (n : ℕ) (s : Fin n → Bool) :=
  {r : J × ℕ × Window // ∀ y, restrictBits n y = s → y ∈ r.2.2}

def excludedTree (V : J → NullHull 0 M) (l : J → ℕ) : CompactTree M :=
  fun n s => ⨅ r : refusedCylinders J n s, ((V r.val.1).val (l r.val.1 + 1) r.val.2.1 r.val.2.2)ᶜ

theorem excluded_push (g : CompleteLatticeHom M N) :
    pushTree g (excludedTree V l) = excludedTree (fun i => (V i).up g) l := by
  funext n s
  simp only [pushTree,excludedTree,_root_.map_iInf,map_compl',NullHull.up]

theorem excluded_complement :
    ∀ᶠ w in residual (Point M),
      (removed (fun i => (V i).read w) l)ᶜ ⊆ branches (excludedTree V l) w := by
  have r (n : ℕ) (s : Fin n → Bool) := stone_all
    (fun r : refusedCylinders J n s => ((V r.val.1).val (l r.val.1 + 1) r.val.2.1 r.val.2.2)ᶜ)
  filter_upwards [eventually_countable_forall.mpr (fun n => eventually_countable_forall.mpr (r n)),
    eventually_countable_forall.mpr fun i => (V i).decides] with w h t x g n
  apply (h n _).mpr
  rintro ⟨⟨i,m,W⟩,b⟩
  rw [map_compl']
  intro d
  have u : (V i).read w (l i + 1) m = W := (t i _ _ _).mp d
  subst W
  exact g (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨m,b x rfl⟩⟩)

theorem point_on_tree (K : CompactTree M) (a : ℕ → M) :
    ∀ᶠ w in residual (Point M), w (inTree K a) → pointName a w ∈ branches K w := by
  have k (n : ℕ) (s : Fin n → Bool) := stone_exists
    (fun i : Fin n => disagreeBit (s i) (a i))
  filter_upwards [eventually_countable_forall.mpr fun n => eventually_countable_forall.mpr (k n)]
    with w u g n
  let s := restrictBits n (pointName a w)
  have d := (trace_le _ _).mpr ((iInf_le _ n).trans (iInf_le _ s) :
    inTree K a ≤ K n s ⊔ ⨆ i : Fin n, disagreeBit (s i) (a i)) g
  change w (K n s ⊔ ⨆ i : Fin n, disagreeBit (s i) (a i)) at d
  rw [SupHomClass.map_sup] at d
  rcases d with t|t
  · exact t
  obtain ⟨i,q⟩ := (u n s).mp t
  change w (disagreeBit (pointName a w i) (a i)) at q
  by_cases e : w (a i) <;> simp [disagreeBit,pointName,e,map_compl'] at q

theorem excluded_disjoint (i : J) (a : ℕ → M) :
    inTree (excludedTree V l) a ⊓ (V i).belongs a = ⊥ := by
  apply bot_unique
  apply (trace_residual_le _ _).mp
  filter_upwards [point_on_tree (excludedTree V l) a,(V i).belongs_read a,(V i).decides]
    with w h u k g
  rw [InfHomClass.map_inf] at g
  obtain ⟨m,r⟩ := mem_iUnion.mp (mem_iInter.mp (u.mp g.2) (l i + 1))
  obtain ⟨n,x⟩ := prefix_in_window r
  let t : refusedCylinders J n (restrictBits n (pointName a w)) :=
    ⟨(i,m,(V i).read w (l i + 1) m),x⟩
  have d := (trace_le _ _).mpr (iInf_le _ t) (h g.1 n)
  change w (((V i).val (l i + 1) m ((V i).read w (l i + 1) m))ᶜ) at d
  rw [map_compl'] at d
  exact (d ((k _ _ _).mpr rfl)).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
