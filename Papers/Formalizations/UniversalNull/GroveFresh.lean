import Formalizations.UniversalNull.NullPromise
import Formalizations.UniversalNull.PrefixBase

/-! Reuse the forest over a prefix for a null mark. Fix an entire
unused key to any symbol having full projection. A basic open in the
forest has the same projection before and after the choice. -/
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

def keyCell (j : ℕ) : Cell := ⟨0,code 0 (j,fun _ => false)⟩

def Grove.letter (j : ℕ) (t : T) : GroveBA f :=
  region ((mark_open (stoneLabel t) (keyCell j)).preimage Grove.tree_cont)

theorem Grove.letter_disjoint (j : ℕ) {t u : T} (d : t ⊓ u = ⊥) :
    Grove.letter f j t ⊓ Grove.letter f j u = ⊥ := by
  rw [← disjoint_iff,letter,letter,region_disjoint,Set.disjoint_left]
  intro x a b
  let y : Input := (j,fun _ => false)
  have h : y ∈ cyl (keyCell j) := rfl
  have p : x.tree.val y (t ⊓ u) := by
    rw [InfHomClass.map_inf]
    exact ⟨a y h,b y h⟩
  simp [d] at p

theorem Grove.fresh (v : GroveBA f) (nv : v ≠ ⊥) (l : ℕ) :
    ∃ j, l ≤ j ∧ ∃ z, z ≠ ⊥ ∧ ∀ t : T, project f t = ⊤ →
      z ≤ project (Grove.base f) (v ⊓ Grove.letter f j t) := by
  obtain ⟨U,h,⟨x,hx⟩,rfl⟩ := region_dense v nv
  obtain ⟨r,q,g,m⟩ := h x hx
  let j := max l q.width
  let P := Grove.patch_open (f := f) r q
  let z := project (Grove.base f) (region P)
  have nz : z ≠ ⊥ := by
    unfold z
    rw [ne_eq,← le_bot_iff,project_le,BotHomClass.map_bot,le_bot_iff]
    exact (region_ne P).mpr ⟨x,g⟩
  refine ⟨j,le_max_left _ _,z,nz,?_⟩
  intro t e
  apply (catStone R).le_iff_le.mp
  unfold z Grove.letter
  rw [← region_inter,Grove.base_project,Grove.base_project]
  apply region_mono
  rintro _ ⟨w,hw,rfl⟩
  have a : w.root ∈ rootOf f '' traceSet t := by rw [rootOf_trace,e]; simp [traceSet]
  obtain ⟨b,hb,rw'⟩ := a
  let w' : Grove f := {
    root := w.root
    tree := ⟨fun y => if y.1 = j then b else w.tree.val y⟩
    agree := fun y => by
      change rootOf f (if y.1 = j then b else w.tree.val y) = _
      split <;> first | exact rw' | exact w.agree y }
  refine ⟨w',⟨m ⟨hw.1,?_⟩,?_⟩,rfl⟩
  · intro y
    by_cases hy : y.1 = j
    · rw [q.away y (hy.symm ▸ le_max_right l q.width)]
      exact mem_univ _
    change (if y.1 = j then b else w.tree.val y) ∈ _
    rw [if_neg hy]
    exact hw.2 y
  intro y hy
  have a : y.1 = j := key_of_mem hy
  change (if y.1 = j then b else w.tree.val y) t
  rwa [if_pos a]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
