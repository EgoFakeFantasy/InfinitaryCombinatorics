import Formalizations.CHBracket.PartParameter
import Formalizations.CHBracket.MeasuredInaccessible

/-!
# From elementary submodels with normal filters to local measures

The strength used here is one model for each parameter of hereditary
size at most κ. Even the ambient transitive model may depend on that
parameter. Inaccessibility follows from the resulting graphs.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

open Reflection

def FilterReflection (κ : Cardinal.{0}) : Prop :=
  ℵ₀ < κ ∧ ∀ x : Z, Light κ x →
    ∃ V : World, ∃ M : Part V, x ∈ M.X ∧ M.Indexed κ ∧ M.closed ∧ Nonempty (NormalFamily M.X κ)

namespace FilterReflection
variable (h : FilterReflection κ)
include h

theorem reflect {x : Z} (t : Light κ x) :
    ∃ W : World, x ∈ W.U ∧ K κ ∈ W.U ∧ W.omegaClosed ∧
      ∃ m : ModelMeasure W κ, m.Normal := by
  obtain ⟨q,b,f⟩ := parameter h.1 t
  obtain ⟨_,M,e,s,c,⟨d⟩⟩ := h.2 q b
  exact ⟨M.W,f M s e,s.contains,s.omegaClosed h.1 c,d.measure s h.1,d.induced_normal s h.1⟩

theorem graphs : MeasuredGraphs κ := by
  intro Y size f
  let a := ZFSet.range fun i => graph (f i)
  have t : Light κ a := light_sequence h.1.le size fun i => graph_light h.1.le (f i)
  obtain ⟨W,p,b,c,m,_⟩ := h.reflect t
  exact ⟨m.source b c,fun i => World.down p (ZFSet.mem_range.mpr ⟨i,rfl⟩)⟩

theorem inaccessible : κ.IsInaccessible := MeasuredGraphs.inaccessible h.graphs h.1

theorem localMeasures : LocalMeasures κ := by
  refine ⟨h.inaccessible,fun x t => ?_⟩
  obtain ⟨W,p,b,c,m,_⟩ := h.reflect t
  exact ⟨W,p,b,c,⟨m⟩⟩

theorem hasHulls : HasHulls κ := h.localMeasures.hasHulls

end FilterReflection

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
