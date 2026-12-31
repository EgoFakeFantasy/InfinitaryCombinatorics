import Formalizations.UniversalNull.NameIntegral
import Formalizations.UniversalNull.TileProjection

/-! The integration and restriction rules for successive complete embeddings. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open Set Filter SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

variable {M A B : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]
    [CompleteBooleanAlgebra B] {i : CompleteLatticeHom M A} {k : CompleteLatticeHom A B}
    {p : Point M → A → ℝ≥0∞} {q : Point A → B → ℝ≥0∞}

theorem StrictName.compose (h : StrictName (project i) p) (g : StrictName (project k) q) :
    ∃ z, StrictName (project (k.comp i)) z ∧
      (∀ b, Continuous (fun x => z x b)) ∧
      ∀ a, ∀ᶠ x in residual (Point M), z x (k a) = p x a := by
  obtain ⟨I⟩ := h.integral
  obtain ⟨w,hw,cw,_⟩ := g.realize
  let z (x : Point M) (b : B) := I.op x (fun y => w y b)
  refine ⟨z,⟨fun x => average_charge (I.op x) (I.unit x) w hw.charge,
    fun b => ⟨_,(I.cont (fun y => w y b)).measurable,EventuallyEq.rfl⟩,?_⟩,
    fun b => I.cont _,fun a => ?_⟩
  · intro b
    rw [project_comp]
    exact I.support h (cw b) (fun y => ((hw.charge y).mono le_top).trans_eq
      (hw.charge y).2.1) (hw.support b)
  dsimp [z]
  have e : (fun y => w y (k a)) = (traceSet a).indicator (fun _ => 1) :=
    hw.pin cw k.toBoundedLatticeHom (Relative.proj_gc k) a
  rw [e]
  exact I.read a

theorem StrictName.restrict {z : Point M → B → ℝ≥0∞}
    (h : StrictName (project (k.comp i)) z) (hk : Function.Injective k) :
    StrictName (project i) (fun x a => z x (k a)) := by
  refine ⟨fun x => (h.charge x).pull k.toBoundedLatticeHom,
    fun a => h.read (k a),fun a => ?_⟩
  simpa only [project_comp,project_map k hk] using h.support (k a)


end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
