import InfinitaryCombinatorics.Principles.MorassTwo.Lifts

/-! # Embeddings with a movable upper endpoint

A bounded embedding can be completed into the specified upper family
by **any** lower arrow from its endpoint. The lifting theorem makes
this property stable under a change of stage.
-/

noncomputable section
namespace InfinitaryCombinatorics.MorassTwo
open Set Cardinal
universe u

variable {X Y A : Type u} [LinearOrder X] [LinearOrder Y] [LinearOrder A]
variable {M : MorassDiagram X Y} {a b c d x y z : X}

open Embedding

namespace Stages
variable (S : Stages M A) {i j k : A}

structure Bounded (i j : A) {x : X} (p : Embedding M (S.θ i) x) : Prop where
  lt : x < S.θ j
  finish : ∀ ⦃r : Embedding M x (S.θ j)⦄, Across r → p ≫ₘ r ∈ S.F i j

variable {S}

theorem Bounded.post {p : Embedding M (S.θ i) x} (h : S.Bounded i j p)
    {t : Embedding M x y} (m : Across t) (l : y < S.θ j) : S.Bounded i j (p ≫ₘ t) :=
  ⟨l,fun _ hr => by rw [assoc]; exact h.finish (m.comp hr)⟩

theorem Bounded.pre {p : Embedding M (S.θ j) x} (h : S.Bounded j k p)
    (ij : i < j) (jk : j < k) {f} (hf : f ∈ S.F i j) : S.Bounded i k (f ≫ₘ p) :=
  ⟨h.lt,fun _ hr => by rw [assoc]; exact S.compose ij jk hf (h.finish hr)⟩

theorem Bounded.map [S.Lifting] {p : Embedding M (S.θ i) x} (h : S.Bounded i j p)
    {g} (ij : i < j) (jk : j < k) (hg : g ∈ S.F j k) (e : g.level x = y) :
    S.Bounded i k (p ≫ₘ g.cut h.lt.le e) := by
  refine ⟨e.symm.trans_lt (g.lt h.lt),?_⟩
  intro t ht
  obtain ⟨s,hs,u,hu,d⟩ := S.lift_at jk hg h.lt e ht
  rw [assoc,d,← assoc]
  exact S.compose ij jk (h.finish hs) hu

theorem Bounded.raise {p : Embedding M (S.θ i) x} (h : S.Bounded i j p)
    (ij : i < j) (step : LastBefore j k) : S.Bounded i k p := by
  have l := (S.successor step).grows
  refine ⟨h.lt.trans l,?_⟩
  intro t m
  obtain ⟨r,s,hr,hs,rfl⟩ := m.factor h.lt.le l.le
  rw [← assoc]
  exact S.compose ij step.1 (h.finish hr) ((S.successor step).left (hs.mem_left l))

theorem bounded_step (S : Stages M A) (step : LastBefore i j) :
    S.Bounded i j (refl M (S.θ i)) := by
  have h := S.successor step
  refine ⟨h.grows,?_⟩
  intro t ht
  rw [refl_then]
  exact h.left (ht.mem_left h.grows)

end Stages
end InfinitaryCombinatorics.MorassTwo
