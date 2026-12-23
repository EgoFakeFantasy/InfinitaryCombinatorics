import Formalizations.UniversalNull.InputJoins
import Formalizations.UniversalNull.RandomPreservation

/-! Full random extensions over arbitrary countably generated probability
spaces. The maps are canonical, independently of any choice of states. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace ProbabilityTheory Synchronous DiagonalDensity
variable {Ω : Type} [MeasurableSpace Ω] [CountablyGenerated Ω]
    {M A : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra A]

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def Extension (μ : Measure Ω) (M : Type*) [CompleteBooleanAlgebra M] := ↥(Rand μ M)

instance extensionBA (T : Type*) [CompleteBooleanAlgebra T] :
    CompleteBooleanAlgebra (Extension μ T) := by
  letI : SupSet (Rand μ T) := ⟨fun s => decoded μ (profile μ s)⟩
  exact { eventBA (order μ T), completeLatticeOfSup (Rand μ T) (lub μ) with }

def present (T : Type*) [CompleteBooleanAlgebra T] : Extension μ T ≃o Rand μ T :=
  OrderIso.refl _

def distribution (T : Type*) [CompleteBooleanAlgebra T] : Law μ T :=
  Classical.choice (law_exists μ T)

def extend (T : Type*) [CompleteBooleanAlgebra T] : CompleteLatticeHom T (Extension μ T) :=
  prefixColumn (present μ T) (distribution μ T)

theorem extend_inj : Function.Injective (extend μ M) :=
  prefix_injective _ _

theorem complete_of_join {C D : Type*} [CompleteBooleanAlgebra C] [CompleteBooleanAlgebra D]
    (g : BoundedLatticeHom C D) (sup : ∀ s, g (sSup s) = sSup (g '' s))
    (s : Set C) : g (sInf s) = sInf (g '' s) := by
  apply compl_injective
  rw [← map_compl',compl_sInf',sup,compl_sInf',image_image,image_image]
  exact congrArg sSup (image_congr fun _ _ => map_compl' g _)

variable (i : CompleteLatticeHom M A)
def rebase : CompleteLatticeHom (Extension μ M) (Extension μ A) :=
  let g : BoundedLatticeHom (Extension μ M) (Extension μ A) :=
    (down (present μ A)).comp ((lift μ i).comp (present μ M : BoundedLatticeHom _ (Rand μ M)))
  have sup : ∀ s, g (sSup s) = sSup (g '' s) := by
    intro s
    exact (lift_lub μ i s (lub μ s)).unique (lub μ _)
  { toFun := g, map_sSup' := sup, map_sInf' := complete_of_join g sup }

theorem rebase_inj (hi : Function.Injective i) : Function.Injective (rebase μ i) :=
  cuts_injective μ i hi

theorem rebase_eq (b) :
    present μ A (rebase μ i b) = lift μ i (present μ M b) := rfl

theorem rebase_comm (a) : rebase μ i (extend μ M a) = extend μ A (i a) := rfl

omit [CountablyGenerated Ω] in
theorem law_project (P : Law μ M) (Q : Law μ A) (b : Rand μ M) :
    Q.proj (lift μ i b) = i (P.proj b) := by
  have e : ∀ᶠ y in residual (Point A), y (Q.proj (lift μ i b)) ↔ y (i (P.proj b)) := by
    filter_upwards [Q.strict.support (lift μ i b),
      (residual_pull i.toBoundedLatticeHom _ (Relative.proj_gc i)).eventually
        (P.strict.support b)] with y hy h
    exact hy.symm.trans (by
      rw [show Q.p y (lift μ i b) = P.p (stonePull i.toBoundedLatticeHom y) b from
        congrFun (P.natural Q i b) y]
      exact h)
  exact le_antisymm ((trace_residual_le _ _).mp (e.mono fun _ h => h.mp))
    ((trace_residual_le _ _).mp (e.mono fun _ h => h.mpr))

theorem project_rebase (b : Extension μ M) :
    project (extend μ A) (rebase μ i b) = i (project (extend μ M) b) := by
  unfold extend
  rw [prefix_project,prefix_project,rebase_eq,law_project]

theorem rebase_project (a : A) :
    project (rebase μ i) (extend μ A a) = extend μ M (project i a) := by
  have test (d : Extension μ M) : d ⊓ project (rebase μ i) (extend μ A a) = ⊥ ↔
      d ⊓ extend μ M (project i a) = ⊥ := by
    rw [project_inf_eq_bot,inf_comm,← project_inf_eq_bot,project_rebase,
      inf_comm,← project_inf_eq_bot,inf_comm,inf_comm d,← project_inf_eq_bot]
  apply le_antisymm
  · rw [← disjoint_compl_right_iff,disjoint_iff,inf_comm,test,compl_inf_eq_bot]
  rw [← disjoint_compl_right_iff,disjoint_iff,inf_comm,← test,compl_inf_eq_bot]

theorem rebase_state {p : Point M → A → ℝ≥0∞} (h : StrictName (project i) p) :
    ∃ z, StrictName (project (rebase μ i)) z ∧
      ∀ a, ∀ᶠ x in residual (Point (Extension μ M)),
        z x (extend μ A a) = p (stonePull (extend μ M).toBoundedLatticeHom x) a := by
  obtain ⟨j,z,_,eq,_,_,hz,_,old⟩ :=
    preserve (present μ M) (present μ A) (distribution μ M) (distribution μ A) h
  have e : j = rebase μ i := by
    apply CompleteLatticeHom.ext
    intro b
    exact (present μ A).injective ((eq b).trans (rebase_eq μ i b).symm)
  subst j
  exact ⟨z,hz,old⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
