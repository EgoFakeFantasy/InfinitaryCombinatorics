import Formalizations.CHBracket.PartialCollapse

/-!
# Collecting partial recursions in ZFC without power set

Collection yields a set of candidate graphs, possibly containing
extra objects. Retain exactly the valid candidates before taking
the union. That union covers all the required predecessors.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace Collapse
variable {W : World} {R : Z} {f : Stage κ → Z}

def Reached (W : World) (R : Z) (f : Stage κ → Z) (i : Stage κ) : Prop :=
  ∃ G ∈ W.U, Valid W (K κ) R G ∧ (idx i).pair (f i) ∈ G

theorem Code.previous (c : Code f R) (k : K κ ∈ W.U) (r : R ∈ W.U)
    (i : Stage κ) (ih : ∀ j, f j ∈ f i → Reached W R f j) :
    ∃ G ∈ W.U, Valid W (K κ) R G ∧ ∀ j, f j ∈ f i → (idx j).pair (f j) ∈ G := by
  let S := {j : Stage κ | f j ∈ f i}
  have s : subsetCode S ∈ W.U :=
    World.section_of k (.edge 1 0 2) ![R,idx i]
      (by intro n;fin_cases n <;> [exact r;exact World.down k (entry i)]) S
      (fun j => c.relation j i)
  let p : Test 4 := .both (checkGraph.sub ![0,2,3]) (.ex (.edge 1 2 0))
  have total : ∀ x ∈ subsetCode S, ∃ G ∈ W.U, Valid W (K κ) R G ∧
      ∃ y ∈ W.U, x.pair y ∈ G := by
    intro x hx
    obtain ⟨j,rfl⟩ := entries.mp (code_subset _ hx)
    obtain ⟨G,g,v,e⟩ := ih j (mem_code.mp hx)
    exact ⟨G,g,v,_,(World.components g e).2,e⟩
  obtain ⟨B,b,m⟩ := World.collect s p ![K κ,R]
    (by intro n;fin_cases n <;> [exact k;exact r]) total
  let D := ZFSet.sep (Valid W (K κ) R) B
  have d : D ∈ W.U :=
    World.cut b checkGraph ![K κ,R] (by intro n;fin_cases n <;> [exact k;exact r])
      (fun _ => ZFSet.mem_sep)
  refine ⟨_,World.union d,join (fun _ a => (ZFSet.mem_sep.mp a).2),fun j t => ?_⟩
  obtain ⟨G,g,v,y,hy,e⟩ := m (idx j) (mem_code.mpr (show j ∈ S from t))
  have a : Valid W (K κ) R G := v
  have u : (idx j).pair y ∈ G := e
  rw [c.unique a j hy u] at u
  exact ZFSet.mem_sUnion.mpr ⟨G,ZFSet.mem_sep.mpr ⟨g,a⟩,u⟩

theorem Code.next (c : Code f R) (k : K κ ∈ W.U) (r : R ∈ W.U)
    {G} (h : G ∈ W.U) (v : Valid W (K κ) R G)
    (i : Stage κ) (prev : ∀ j, f j ∈ f i → (idx j).pair (f j) ∈ G) : f i ∈ W.U := by
  let p : Test 5 := .exIn 1 (.both (.edge 3 0 4) (.edge 5 0 1))
  have b := World.union (World.union h)
  refine World.cut b p ![K κ,R,idx i,G]
    (by intro n;fin_cases n <;> [exact k;exact r;exact World.down k (entry i);exact h]) ?_
  intro z
  change z ∈ f i ↔ z ∈ G.sUnion.sUnion ∧
    ∃ x ∈ K κ, x.pair (idx i) ∈ R ∧ x.pair z ∈ G
  constructor
  · intro t
    obtain ⟨j,rfl⟩ := c.covers _ _ t
    exact ⟨(World.projections (prev j t)).2,_,entry j,(c.relation _ _).mpr t,prev j t⟩
  rintro ⟨t,x,a,l,e⟩
  obtain ⟨j,rfl⟩ := entries.mp a
  rw [c.unique v j (World.down b t) e]
  exact (c.relation _ _).mp l

end Collapse

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
