import InfinitaryCombinatorics.Principles.MorassTwo.Pivot
import Mathlib.SetTheory.Cardinal.Cofinality.Club

/-! # The arrows singled out by the diagonal

The map ρ locates upper indices in the lower order. At the cuts
in C, the earlier endpoints converge to ρ i, but the endpoint
at i has already passed it. The same arrows handle every eventual
factorization and every eventual point lift.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set
universe u
variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y}

namespace Stages
variable (S : Stages M A) (ρ : A → X)

structure Centre (i j : A) (d : Arrow M) : Prop where
  lt : i < j
  src : d.src = ρ i
  dst : d.dst = ρ j
  interior : ρ i < S.θ i
  hit : ∃ f ∈ S.F i j, f.Pivot d

structure JumpAt (k i : A) : Prop where
  lt : i < k
  nonempty : ∃ j, j < i
  limit : ¬ ∃ j, LastBefore j i
  below : ∀ j < i, S.θ j < ρ i
  cofinal : ∀ y < ρ i, ∃ j < i, y < S.θ j
  high : ρ i < S.θ i

structure Spine (k : A) (C : Set A) (e : C → Arrow M) : Prop where
  unbounded : ∀ i < k, ∃ j ∈ C, i < j
  closed : ∀ i < k, (∃ j < i, j ∈ C) → (∀ x < i, ∃ j < i, x < j ∧ j ∈ C) → i ∈ C
  jump : ∀ i : C, S.JumpAt ρ k i
  centre : ∀ i : C, S.Centre ρ i k (e i)
  triangle : ∀ i j : C, i < j → ∃ r, S.Centre ρ i j r ∧
    ∃ l : r.dst = (e j).src, e i = r.thenMap (e j) l
  factors : ∀ d : Arrow M, d.dst = ρ k → ∃ j < k, ∀ i : C, j < i.val →
    ∃ r : Arrow M, ∃ l : r.dst = (e i).src, d = r.thenMap (e i) l
  points : ∀ y ∈ M.L (ρ k), ∃ j < k, ∀ i : C, j < i.val →
    ∃ x ∈ M.L (e i).src, (e i).fn x = y

namespace Spine
variable {S ρ} {k : A} {C : Set A} {e : C → Arrow M}
variable (p : S.Spine ρ k C e)
include p

theorem club : IsClub {i : Iio k | i.val ∈ C} := by
  constructor
  · intro d sub ne _ a lub
    by_cases mem : a ∈ d
    · exact sub mem
    have lt {x} (m : x ∈ d) : x < a := (lub.1 m).lt_of_ne (fun eq => mem (eq ▸ m))
    obtain ⟨x,m⟩ := ne
    refine p.closed a.val a.property ⟨x.val,lt m,sub m⟩ ?_
    intro y ya
    have h : ∃ z ∈ d, y < z.val := by
      by_contra! no
      have le : a ≤ (⟨y,ya.trans a.property⟩ : Iio k) := lub.2 fun z hz => no z hz
      exact ya.not_ge le
    obtain ⟨z,hz,yz⟩ := h
    exact ⟨z.val,lt hz,yz,sub hz⟩
  intro i
  obtain ⟨j,m,l⟩ := p.unbounded i.val i.property
  exact ⟨⟨j,(p.jump ⟨j,m⟩).lt⟩,m,show i.val ≤ j from l.le⟩

theorem not_continuous {i : A} (ik : i < k) :
    ∃ j ∈ C, i < j ∧ ¬ (∀ y < S.θ j, ∃ t < j, y < S.θ t) := by
  obtain ⟨j,m,l⟩ := p.unbounded _ ik
  have v := p.jump ⟨j,m⟩
  refine ⟨j,m,l,?_⟩
  intro h
  obtain ⟨t,tj,r⟩ := h _ v.high
  exact (v.below t tj).not_gt r

end Spine
end Stages
end InfinitaryCombinatorics.MorassTwo
