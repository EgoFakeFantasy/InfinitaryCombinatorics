import Formalizations.CHBracket.PowerFixed

/-!
# Preservation of the power set of κ

Every subset of κ in the target is the trace of an internal
membership table. Weak amenability supplies that trace in the
source. The forward implication only uses separation.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower
variable {W : World} {n m : ℕ}

namespace Source
variable (S : Source κ)

theorem on_k {x : Z} (h : x ∈ S.W.U) {z : Z} (e : z ∈ K κ) :
    z ∈ x ↔ z ∈ S.j x := by
  obtain ⟨i,rfl⟩ := entries.mp e
  have t : idx i ∈ x ↔ S.j (idx i) ∈ S.j x :=
    S.embedding.member (World.down S.k (entry i)) h
  rwa [S.fixed] at t

theorem forward {x : Z} (s : x ⊆ K κ) (h : x ∈ S.W.U) : x ∈ S.world.U := by
  have a := World.down (S.maps S.k) S.moves
  refine World.cut a (Test.mem 0 1 : Test 2) (fun _ => S.j x) (fun _ => S.maps h) ?_
  intro z
  change z ∈ x ↔ z ∈ K κ ∧ z ∈ S.j x
  exact ⟨fun u => ⟨s u,(S.on_k h (s u)).mp u⟩,fun u => (S.on_k h u.1).mpr u.2⟩

theorem trace (a : S.T) :
    subsetCode {i : Stage κ | ∀ᶠ j in S.U, idx i ∈ (a.f j).val} ∈ S.W.U := by
  let p : Test 3 := .ex (.both (.edge 3 1 0) (.mem 2 0))
  let G := graphOn fun j => (a.f j).val
  have test (i j : Stage κ) :
      p.eval S.W (Fin.cons (idx j) (Fin.cons (idx i) ![G])) ↔ idx i ∈ (a.f j).val := by
    change (∃ y ∈ S.W.U, (idx j).pair y ∈ G ∧ idx i ∈ y) ↔ _
    constructor
    · rintro ⟨y,_,b,t⟩
      rw [show (a.f j).val = y from graphOn_iff.mp b]
      exact t
    exact fun t => ⟨_,(a.f j).property,graphOn_iff.mpr rfl,t⟩
  obtain ⟨R,r,e⟩ := S.C.table p ![G] (by intro k;fin_cases k;exact a.graph)
    (fun i j => idx i ∈ (a.f j).val) test
  have eq : {i : Stage κ | ∀ᶠ j in S.U, idx i ∈ (a.f j).val} =
      {i : Stage κ | ∀ᶠ j in S.U, rowOf R i j} :=
    Set.ext fun i => by
      simp only [mem_ofPred_eq]
      exact eventually_congr (Eventually.of_forall fun j => (e i j).symm)
  rw [eq]
  exact S.d.trace S.k R r

theorem backward {x : Z} (s : x ⊆ K κ) (h : x ∈ S.world.U) : x ∈ S.W.U := by
  obtain ⟨a,e⟩ := S.elems.mp h
  subst x
  have d : S.collapse a = subsetCode {i : Stage κ | ∀ᶠ j in S.U, idx i ∈ (a.f j).val} := by
    apply ZFSet.ext
    intro z
    by_cases hz : z ∈ K κ
    · obtain ⟨i,rfl⟩ := entries.mp hz
      rw [mem_code]
      have t := S.collapse_mem (S.point i) a
      rw [S.at_point] at t
      exact t
    exact iff_of_false (fun t => hz (s t)) (fun t => hz (code_subset _ t))
  rw [d]
  exact S.trace a

def seed : CriticalSeed S.W κ where
  base := S.k
  V := S.world
  e := S.embedding
  fixed := S.fixed
  moves := S.moves
  preserves _ s := ⟨S.forward s,S.backward s⟩

end Source

end InternalPower

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
