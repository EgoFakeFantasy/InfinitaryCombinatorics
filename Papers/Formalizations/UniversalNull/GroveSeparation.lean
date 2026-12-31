import Formalizations.UniversalNull.GroveMesh
import Formalizations.UniversalNull.PairGrid

/-! The two-copy hypothesis forces simultaneous separation of every
pair of different input branches on a residual set of forests. -/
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

variable (x : ℕ → T) (c : Columns f f) (diff : equalReal x c.left c.right = ⊥)

include hi diff in
theorem grove_separate_at (n : ℕ) :
    ∀ᶠ w in residual (Grove f), ∀ y z : Input, y.1 < n → z.1 < n →
      code n y ≠ code n z → different x (w.tree.val y) (w.tree.val z) := by
  let D := {w : Grove f | ∀ y z : Input, y.1 < n → z.1 < n →
    code n y ≠ code n z → different x (w.tree.val y) (w.tree.val z)}
  apply mem_of_superset (residual_of_dense_open (isOpen_interior (s := D)) ?_) interior_subset
  rw [dense_iff_inter_open]
  rintro U hU ⟨v,hv⟩
  obtain ⟨r,q,h,l⟩ := hU v hv
  let m := max q.width n
  let k := max q.depth n
  obtain ⟨p,np,sub⟩ := mesh_refine f (m := m) (k := k) v r q h (le_max_left _ _) (le_max_left _ _)
  obtain ⟨t,nt,le,hsep⟩ := separated_tuple f x c diff (p.block_open f) np
  obtain ⟨u,hu⟩ := mesh_positive f hi t nt
  have low : t.gate f meshCell ⊆ p.gate f meshCell := by
    intro w hw
    have e (a : Grid m k → Input) (ha : ∀ i, a i ∈ cyl (meshCell i)) :
        p.holds f (Grove.gather f w a) :=
      le ⟨hw.1,fun i => mem_iInter.mp hw.2 i _ (ha i)⟩
    refine ⟨(e cellAt (fun i => put_mem (meshCell i) _)).1,mem_iInter.mpr ?_⟩
    intro i y hy
    classical
    let a := fun j => if j = i then y else cellAt j
    have ha (j) : a j ∈ cyl (meshCell j) := by
      unfold a
      split
      · rename_i eq; rwa [eq]
      exact put_mem (meshCell j) _
    have hz : w.tree.val (a i) ∈ (p.slot i).val := (e a ha).2 i
    simpa only [a,if_true] using hz
  refine ⟨u,l (sub (low hu)),interior_maximal ?_ (t.gate_open f (c := meshCell)) hu⟩
  intro w hw y z a b ne
  have ym : y.1 < m := a.trans_le (le_max_right _ _)
  have zm : z.1 < m := b.trans_le (le_max_right _ _)
  have d : code k y ≠ code k z := fun e => ne (KeyFiltration.truncate (le_max_right _ _) e)
  obtain ⟨s,hs,ey,ez⟩ := mesh_select f t w hw y z ym zm d
  rw [← ey,← ez]
  exact hsep s hs _ _ (fun h => d (mesh_code h))

include hi diff in
theorem grove_separate :
    ∀ᶠ w in residual (Grove f), ∀ y z, y ≠ z → different x (w.tree.val y) (w.tree.val z) := by
  filter_upwards [eventually_countable_forall.mpr (grove_separate_at f hi x c diff)]
    with w hw y z ne
  by_contra no
  have eq (n) : code n y = code n z := by
    let m := n + y.1 + z.1 + 1
    have e : code m y = code m z := Classical.byContradiction fun d =>
      no (hw m y z (by omega) (by omega) d)
    exact KeyFiltration.truncate (by omega) e
  apply ne
  have eh := congrArg Prod.fst (eq 0)
  refine Prod.ext eh ?_
  funext n
  exact congrFun (congrArg Prod.snd (eq (n+1))) ⟨n,Nat.lt_succ_self _⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
