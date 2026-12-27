import Formalizations.CHBracket.CriticalPoint

/-!
# The source and target have the same subsets of κ

A subset in the source is cut out of the image by intersecting
with κ. A subset in the target is the trace of one representative,
so the construction has put it in the source.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal Filter
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
namespace Reflection
variable {κ : Cardinal.{0}} {m : MeasureAt κ} {n : ℕ}
namespace Samples
variable (S : Samples m)

theorem image_on_k {x : Z} (h : x ∈ S.source.U) {z : Z} (e : z ∈ K κ) :
    z ∈ x ↔ z ∈ S.j x := by
  obtain ⟨i,rfl⟩ := entries.mp e
  have t : idx i ∈ x ↔ S.j (idx i) ∈ S.j x :=
    S.embedding.member (S.src_hit (S.position i).property) h
  rwa [S.fixed] at t

theorem forward {x : Z} (s : x ⊆ K κ) (h : x ∈ S.source.U) : x ∈ S.target.U := by
  have a : K κ ∈ S.target.U := S.target.transitive.subset_of_mem (S.maps S.hasK) S.moves
  refine World.cut (W := S.target.world) a (Test.mem 0 1 : Test 2) (fun _ => S.j x)
    (fun _ => S.maps h) ?_
  intro z
  change z ∈ x ↔ z ∈ K κ ∧ z ∈ S.j x
  exact ⟨fun u => ⟨s u,(S.image_on_k h (s u)).mp u⟩,
    fun u => (S.image_on_k h u.1).mpr u.2⟩

theorem trace_on_k (a : S.tgt) {z : Z} (e : z ∈ K κ) :
    z ∈ S.collapse a ↔ ∀ᶠ i in m.U, z ∈ (a.val i).val := by
  obtain ⟨j,rfl⟩ := entries.mp e
  have t := S.collapse_mem (S.point j) a
  rw [S.at_point] at t
  exact t

theorem backward {x : Z} (s : x ⊆ K κ) (h : x ∈ S.target.U) : x ∈ S.source.U := by
  obtain ⟨a,e⟩ := S.target.elems.mp h
  change S.collapse a = x at e
  subst x
  have eq : S.collapse a = (shadow m a.val).val := by
    apply ZFSet.ext
    intro z
    rw [shadow_spec]
    exact ⟨fun u => ⟨s u,(S.trace_on_k a (s u)).mp u⟩,
      fun u => (S.trace_on_k a u.1).mpr u.2⟩
  rw [eq]
  exact S.src_hit (S.traces a.val a.property)

theorem preserves (x : Z) (s : x ⊆ K κ) : x ∈ S.source.U ↔ x ∈ S.target.U :=
  ⟨S.forward s,S.backward s⟩

def witness : Witness κ where
  toKModel := S.initial
  V := S.target.world
  e := S.embedding
  fixed := S.fixed
  moves := S.moves
  preserves := S.preserves

end Samples
end Reflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
