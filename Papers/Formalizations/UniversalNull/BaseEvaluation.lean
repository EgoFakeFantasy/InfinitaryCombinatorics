import Formalizations.UniversalNull.NameIntegral
import Formalizations.UniversalNull.TileProjection

/-! A conditional integral fixes bounded continuous functions coming
from the base. This gives the full random marginal even for moving sets. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    {p : Point M → A → ℝ≥0∞} {i : CompleteLatticeHom M A}
    (I : NameIntegral p) (h : StrictName (project i) p)

include h in
theorem NameIntegral.full (x : Point M) (a : M) (hx : x a) :
    I.op x ((traceSet (i a)).indicator (fun _ => 1)) = 1 := by
  apply clopen_eq (I.cont _) _ x hx
  filter_upwards [I.read (i a),h.truth i.toBoundedLatticeHom (Relative.proj_gc i) a] with y e hy
  exact fun k => e.trans (hy k)

include h in
theorem NameIntegral.empty (x : Point M) (a : M) (hx : ¬ x a) :
    I.op x ((traceSet (i a)).indicator (fun _ => 1)) = 0 := by
  apply clopen_eq (I.cont _) (a := aᶜ) _ x (by rw [map_compl']; exact hx)
  filter_upwards [I.read (i a),h.support (i a)] with y e hy
  rw [map_compl',e]
  intro no
  apply nonpos_iff_eq_zero.mp
  apply not_lt.mp
  exact fun lt => no ((trace_le _ _).mpr ((Relative.proj_gc i).l_u_le a) (hy.mp lt))

include h in
theorem NameIntegral.eval (f : Point M → ℝ≥0∞) (cf : Continuous f)
    (one : ∀ y, f y ≤ 1) (x : Point M) :
    I.op x (fun y => f (stonePull i.toBoundedLatticeHom y)) = f x := by
  let G := fun y => f (stonePull i.toBoundedLatticeHom y)
  apply le_antisymm
  · by_contra! gt
    obtain ⟨r,hr,lt⟩ := exists_between gt
    have op : IsOpen {y | f y < r} := isOpen_lt cf continuous_const
    obtain ⟨a,ha,sub⟩ := op x hr
    have off := I.empty h x aᶜ (by rw [map_compl']; exact not_not.mpr ha)
    have upper : G ≤ (fun _ => r) + (traceSet (i aᶜ)).indicator (fun _ => 1) := by
      intro y
      rw [Pi.add_apply]
      by_cases hy : y (i a)
      · exact (show G y < r from sub (show stonePull i.toBoundedLatticeHom y a from hy)).le.trans
          le_self_add
      have yes : y (i aᶜ) := by rw [map_compl',map_compl']; exact hy
      rw [indicator_of_mem (show y ∈ traceSet (i aᶜ) from yes)]
      exact (one _).trans le_add_self
    have le := RandomState.mono (I.op x) upper
    rw [map_add,I.unit,off,add_zero] at le
    exact lt.not_ge le
  by_contra! gt
  obtain ⟨r,hr,lt⟩ := exists_between gt
  have op : IsOpen {y | r < f y} := isOpen_lt continuous_const cf
  obtain ⟨a,ha,sub⟩ := op x lt
  have lower : (fun y => r * (traceSet (i a)).indicator (fun _ => 1) y) ≤ G := by
    intro y
    by_cases hy : y (i a)
    · simp only [indicator_of_mem (show y ∈ traceSet (i a) from hy),mul_one]
      exact (show r < G y from sub (show stonePull i.toBoundedLatticeHom y a from hy)).le
    simp [indicator_of_notMem (show y ∉ traceSet (i a) from hy)]
  have le := RandomState.mono (I.op x) lower
  rw [I.hom _ _ (ne_top_of_lt lt),I.full h x a ha,mul_one] at le
  exact hr.not_ge le

theorem equal_continuous {f g : Point M → ℝ≥0∞} (cf : Continuous f)
    (cg : Continuous g) (eq : f =ᶠ[residual _] g) : f = g := by
  funext x
  by_contra no
  obtain ⟨y,hy,e⟩ := (dense_of_mem_residual eq).inter_open_nonempty _
    (isOpen_ne_fun cf cg) ⟨x,no⟩
  exact hy e


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
