import Formalizations.CHBracket.MeasureRows
import Formalizations.CHBracket.RamseyHulls
import Formalizations.CHBracket.Hereditary
import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# Parameterized countably closed models with weakly amenable measures

The full hypothesis records the size and rank layer of the source,
its well-orders and normality. The proof uses a weaker version that
omits those facts. One collection of graphs is a single parameter
of hereditary size at most κ.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

variable {κ : Cardinal.{0}}

open Reflection

/-- The three assumptions of §9.1, including internal normality. -/
def SectionNine (κ : Cardinal.{0}) : Prop :=
  κ.IsInaccessible ∧ ∀ a : Z, Light κ a →
    ∃ W : World, W.U.card = κ ∧ W.hasWellOrders ∧ a ∈ W.U ∧
      K κ ∈ W.U ∧ ZFSet.vonNeumann κ.ord ∈ W.U ∧ W.omegaClosed ∧
      ∃ m : ModelMeasure W κ, m.Normal

/-- Countable closure is still required. All longer intersections
are handled inside the source. -/
def LocalMeasures (κ : Cardinal.{0}) : Prop :=
  κ.IsInaccessible ∧ ∀ a : Z, Light κ a →
    ∃ W : World, a ∈ W.U ∧ K κ ∈ W.U ∧ W.omegaClosed ∧ Nonempty (ModelMeasure W κ)

theorem SectionNine.localMeasures (h : SectionNine κ) : LocalMeasures κ := by
  refine ⟨h.1,fun a t => ?_⟩
  obtain ⟨W,_,_,p,b,_,c,m,_⟩ := h.2 a t
  exact ⟨W,p,b,c,⟨m⟩⟩

theorem graph_light (u : ℵ₀ ≤ κ) (f : Stage κ → Stage κ) : Light κ (graph f) := by
  have k := light_k u
  exact light_sequence u (mk_ord_toType κ).le fun i =>
    (k.down (entry i)).pair u (k.down (entry (f i)))

theorem LocalMeasures.measuredGraphs (h : LocalMeasures κ) : MeasuredGraphs κ := by
  intro Y size f
  have u := h.1.aleph0_lt.le
  let a := ZFSet.range fun i => graph (f i)
  have t : Light κ a := light_sequence u size fun i => graph_light u (f i)
  obtain ⟨W,p,b,c,⟨m⟩⟩ := h.2 a t
  exact ⟨m.source b c,fun i => World.down p (ZFSet.mem_range.mpr ⟨i,rfl⟩)⟩

theorem LocalMeasures.hasHulls (h : LocalMeasures κ) : HasHulls κ :=
  MeasuredGraphs.hasHulls h.measuredGraphs h.1

theorem SectionNine.hasHulls (h : SectionNine κ) : HasHulls κ :=
  h.localMeasures.hasHulls

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
