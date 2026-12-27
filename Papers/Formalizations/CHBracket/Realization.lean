import Formalizations.CHBracket.Samples

/-!
# Turning a family of representatives into a transitive set

The interpretation of membership is enough. The verification of all
first-order formulas and of the axioms is shared by the two models.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection
variable {κ : Cardinal.{0}} {m : MeasureAt κ} {n : ℕ}

structure Realization (m : MeasureAt κ) where
  T : Type 1
  size : Fits κ T
  inh : Nonempty T
  val : T → Z
  closed : ∀ a z, z ∈ val a → ∃ b, val b = z
  run : T → Stream κ
  mem : ∀ a b, val a ∈ val b ↔ ∀ᶠ i in m.U, E (run a i) (run b i)
  sep : ∀ a b, ∃ z, run z = (pointwise m).d (run a) (run b)
  skolem : ∀ {n : ℕ} (φ : Formula 1 (n+1)) (b : Fin n → T) (f : ℕ → T),
    ∃ z, run z = (pointwise m).p φ (run ∘ b) (run ∘ f)

namespace Realization
variable (A : Realization m)

def U : Z := by
  let := A.size.small
  exact ZFSet.range A.val

theorem elems {z : Z} : z ∈ A.U ↔ ∃ a, A.val a = z := by
  let := A.size.small
  exact ZFSet.mem_range (f := A.val) (x := z)

theorem hit (a : A.T) : A.val a ∈ A.U := A.elems.mpr ⟨a,rfl⟩
def out (a : A.T) : ↥A.U := ⟨A.val a,A.hit a⟩

theorem transitive : A.U.IsTransitive := by
  intro z hz y hy
  obtain ⟨a,rfl⟩ := A.elems.mp hz
  exact A.elems.mpr (A.closed _ _ hy)

theorem inhabited : Nonempty ↥A.U := A.inh.map A.out

theorem onto : Function.Surjective A.out := by
  intro x
  obtain ⟨a,ha⟩ := A.elems.mp x.property
  exact ⟨a,Subtype.ext ha⟩

def frame : Frame m where
  T := A.T
  model := structureOn A.U A.inhabited
  out := A.out
  onto := A.onto
  run := A.run
  mem := A.mem
  separate a b := by
    obtain ⟨z,hz⟩ := A.sep a b
    exact ⟨z,congrFun hz⟩
  skolem φ b f := by
    obtain ⟨z,hz⟩ := A.skolem φ b f
    exact ⟨z,congrFun hz⟩

theorem extensional : Extensional A.frame.model := by
  constructor
  intro x y h
  exact Subtype.ext (ZFSet.ext fun z =>
    ⟨fun u => (h ⟨z,A.transitive.subset_of_mem x.property u⟩).mp u,
     fun u => (h ⟨z,A.transitive.subset_of_mem y.property u⟩).mpr u⟩)

def world : World :=
  ⟨A.U,A.transitive,A.inhabited,A.frame.models A.extensional⟩

theorem satisfy (φ : Formula 1 n) (b : Fin n → A.T) (f : ℕ → A.T) :
    ∀ᶠ i in m.U,
      Formula.satisfies (ℳ := A.world.M) ⟨A.out ∘ b,A.out ∘ f⟩ φ ↔
      Formula.satisfies (ℳ := ambient m.unc.le)
        ⟨fun k => A.run (b k) i,fun k => A.run (f k) i⟩ φ :=
  A.frame.los φ b f

end Realization
end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
