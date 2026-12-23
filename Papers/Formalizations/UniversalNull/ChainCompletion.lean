import Formalizations.UniversalNull.BooleanChain
import Formalizations.UniversalNull.UnionReading

/-! Complete stage maps and density in the regular-open completion of
the directed union. No chain condition is required. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open Relative
open scoped InfinitaryCombinatorics.Forcing
variable {κ : Type u} [Preorder κ] {B C : κ → Type u}
    [∀ j, CompleteBooleanAlgebra (B j)] [∀ j, CompleteBooleanAlgebra (C j)]
variable [IsDirectedOrder κ] (E : BooleanChain B)

def BooleanChain.into (i : κ) : CompleteLatticeHom (B i) E.limit :=
  (embed_positive _ (E.lower_projection i)).choose

theorem BooleanChain.into_inj (i : κ) : Function.Injective (E.into i) :=
  (embed_positive _ (E.lower_projection i)).choose_spec.1

theorem BooleanChain.project_into (i : κ) (p : ChainNode E) :
    project (E.into i) (cone p) = E.lower i p :=
  (embed_positive _ (E.lower_projection i)).choose_spec.2 p

theorem BooleanChain.into_cone (p : ChainNode E) :
    E.into p.stage p.val = cone p := by
  apply le_antisymm
  · apply (cone_span _).2
    rintro _ ⟨h,q,rfl⟩
    apply cone_le_of_dense
    intro t le
    obtain ⟨z,s,l⟩ := exists_ge_ge p.stage t.stage
    have b := (project_le _).mpr ((cone_mono le).trans h)
    rw [E.project_into,E.lower_eq t s l,project_le] at b
    let r : ChainNode E := ⟨z,E.step l t.val,E.step_ne l t.pos⟩
    exact ⟨r,⟨l,le_rfl⟩,cone_mono ⟨s,b⟩⟩
  rw [← project_le,E.project_into,E.lower_up p le_rfl,E.self]

theorem BooleanChain.into_step {i j : κ} (h : i ≤ j) :
    (E.into j).comp (E.step h) = E.into i := by
  apply CompleteLatticeHom.ext
  intro x
  apply completion_ext
  intro p
  obtain ⟨k,s,t⟩ := exists_ge_ge j p.stage
  rw [CompleteLatticeHom.comp_apply,← project_le (E.into j),← project_le (E.into i),E.project_into,E.project_into,
    E.lower_eq p s t,E.lower_eq p (h.trans s) t,project_le,project_le,E.step_step]

theorem BooleanChain.into_old {i j : κ} (h : i ≤ j) (x : B i) :
    E.into j (E.step h x) = E.into i x := DFunLike.congr_fun (E.into_step h) x

theorem BooleanChain.dense (x : E.limit) (nx : x ≠ ⊥) :
    ∃ i z, E.into i z ≠ ⊥ ∧ E.into i z ≤ x := by
  obtain ⟨_,⟨p,rfl⟩,le⟩ := cone_dense.2 x nx
  exact ⟨p.stage,p.val,by rw [E.into_cone]; exact cone_pos _,by rw [E.into_cone]; exact le⟩

theorem BooleanChain.dense_ne (x : E.limit) (nx : x ≠ ⊥) :
    ∃ i z, z ≠ ⊥ ∧ E.into i z ≤ x := by
  obtain ⟨i,z,n,l⟩ := E.dense x nx
  exact ⟨i,z,fun h => n (by rw [h,BotHomClass.map_bot]),l⟩

theorem BooleanChain.ext_limit {T : Type u} [CompleteBooleanAlgebra T]
    (f g : CompleteLatticeHom E.limit T) (eq : ∀ i x, f (E.into i x) = g (E.into i x)) :
    f = g := union_ext E.into E.dense f g eq

theorem BooleanChain.project_step {i j : κ} (h : i ≤ j) (x : B j) :
    project (E.into i) (E.into j x) = project (E.step h) x := by
  rw [← E.into_step h,project_comp,project_map _ (E.into_inj j)]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
