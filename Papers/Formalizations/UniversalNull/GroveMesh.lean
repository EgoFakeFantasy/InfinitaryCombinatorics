import Formalizations.UniversalNull.TupleTopology

/-! A finite mesh separates every two branches with different visible
codes on the prescribed finite set of keys. The new row is chosen in
one relative power over the entire prefix. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open Relative
variable {R T : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra T]
    (f : CompleteLatticeHom R T)
variable (hi : Function.Injective f)

variable {m k : ℕ}

def meshCell (i : Grid m k) : Cell := ⟨k,i.1.val,i.2⟩

theorem mesh_apart : Apart (meshCell (m := m) (k := k)) := by
  intro i j ne
  apply disjoint_left.mpr
  intro y a b
  have e : (i.1.val,i.2) = (j.1.val,j.2) :=
    (show code k y = (i.1.val,i.2) from a).symm.trans b
  exact ne (Prod.ext (Fin.ext (Prod.mk.inj e).1) (Prod.mk.inj e).2)

def meshAt (k : ℕ) (y : Input) (h : y.1 < m) : Grid m k := (⟨y.1,h⟩,(code k y).2)

theorem mesh_code {y z : Input} {a : y.1 < m} {b : z.1 < m}
    (e : meshAt k y a = meshAt k z b) : code k y = code k z :=
  congrArg (fun i : Grid m k => (i.1.val,i.2)) e

theorem mesh_refine (v : Grove f) (r : R) (q : Box (Point T))
    (h : v ∈ Grove.patch r q) (mw : q.width ≤ m) (kd : q.depth ≤ k) :
    ∃ p : FibreRow R T (Grid m k), (p.block f).Nonempty ∧
      p.gate f meshCell ⊆ Grove.patch r q := by
  let p : FibreRow R T (Grid m k) := ⟨r,fun i => ⟨_,q.cl (cellAt i)⟩⟩
  refine ⟨p,⟨Grove.gather f v cellAt,h.1,fun _ => h.2 _⟩,?_⟩
  intro x hx
  refine ⟨hx.1,fun y => ?_⟩
  by_cases a : y.1 < m
  · let i := meshAt k y a
    have e : code k (cellAt i) = code k y := put_mem (meshCell i) _
    rw [← q.const _ _ (KeyFiltration.truncate kd e)]
    exact mem_iInter.mp hx.2 i y rfl
  rw [q.away y (mw.trans (le_of_not_gt a))]
  exact mem_univ _

include hi in
theorem mesh_positive (p : FibreRow R T (Grid m k)) (n : (p.block f).Nonempty) :
    (p.gate f meshCell).Nonempty := by
  obtain ⟨z,hz⟩ := n
  obtain ⟨x,h,e⟩ := Grove.draw f hi z mesh_apart
  refine ⟨x,show x.root p.root by rw [h]; exact hz.1,mem_iInter.mpr ?_⟩
  intro i y hy
  rw [e i y hy]
  exact hz.2 i

theorem mesh_select (p : FibreRow R T (Grid m k)) (v : Grove f) (h : v ∈ p.gate f meshCell)
    (y z : Input) (a : y.1 < m) (b : z.1 < m) (ne : code k y ≠ code k z) :
    ∃ w ∈ p.block f, w.slot (meshAt k y a) = v.tree.val y ∧
      w.slot (meshAt k z b) = v.tree.val z := by
  classical
  let i := meshAt k y a
  let j := meshAt k z b
  have d : j ≠ i := fun e => ne (mesh_code e.symm)
  let g := fun t => if t = i then y else if t = j then z else cellAt t
  have hg (t) : g t ∈ cyl (meshCell t) := by
    unfold g
    split
    · rename_i e; rw [e]; rfl
    split
    · rename_i e; rw [e]; rfl
    exact put_mem (meshCell t) _
  refine ⟨Grove.gather f v g,⟨h.1,fun t => mem_iInter.mp h.2 t _ (hg t)⟩,?_,?_⟩
  · change v.tree.val (g i) = _
    simp [g]
  change v.tree.val (g j) = _
  simp [g,d]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
