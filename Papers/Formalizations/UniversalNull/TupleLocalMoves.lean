import Formalizations.UniversalNull.DensityTransport
import Formalizations.UniversalNull.ForestFinite

/-! A simultaneous action on each finite tuple. We keep compression
available on the growing base even when only local density was requested. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open MeasurableSpace
universe v
variable {κ : Type v} [Preorder κ] [IsDirectedOrder κ]
    {B : κ → Type u} [∀ i, CompleteBooleanAlgebra (B i)]
    {A : Type u} [CompleteBooleanAlgebra A]
variable {ι ρ : Type} [Fintype ι] [Fintype ρ]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


def tupleMotion (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i}) (ι : Type) [Fintype ι] : Motion Move (ι → Input) (inputs b a ι) where
  k g y i := g⁻¹ • y i
  meas g := Measurable.of_eval fun i => (measurable_move _).comp (measurable_pi_apply i)
  ae g := nonsingular_many b a hb ha _
  one y := by funext i; simp
  mul g h y := by funext i; simp [mul_smul]

theorem rectangle_meas (c : ι → Cell) : MeasurableSet (rectangle c) :=
  MeasurableSet.pi countable_univ fun i _ => cyl_measurable (c i)

theorem region_cell (c : Cell) : Region (cyl c) := by
  have e : support (fun _ : Unit => c) = cyl c := by ext x; simp [support]
  exact e ▸ region_of_support (fun _ : Unit => c)
    (by rw [e]; exact ⟨_,put_mem c (fun _ => false)⟩)

variable (F : Stages B A)

def LocalTuple (ι : Type) [Fintype ι] :=
  Compresses (law b a) (F.act.append (tupleMotion b a hb ha ι)) ∧
    ∀ c : ι → Cell, Apart c → ∀ H : Subgroup Move, (∀ i, localGroup (cyl (c i)) ≤ H) →
      (F.append (tupleMotion b a hb ha ι)).DenseAt H (inputEvent (inputs b a ι) A (rectangle c))

omit [IsDirectedOrder κ] in
theorem local_empty [IsEmpty ι] (comp : Compresses (law b a) F.act)
    (dense : ∀ v, v ≠ ⊥ → ∃ z, F.Old z ∧ z ≠ ⊥ ∧ z ≤ v) :
    LocalTuple b a hb ha F ι := by
  let s := tupleMotion b a hb ha ι
  obtain ⟨e,he⟩ := unique_extend (γ := inputs b a ι) (A := A)
  have comm (g p) : e (F.act.map g p) = (F.append s).act.map g (e p) := by
    rw [he,he]
    rfl
  refine ⟨comp.transfer e comm,?_⟩
  intro c _ H _
  refine ((F.dense_empty dense).shrink (bot_le : (⊥ : Subgroup Move) ≤ H)).transfer e ?_
    comm (fun z hz => by rw [he]; exact hz.append F s)
  rw [TopHomClass.map_top,show rectangle c = univ from
    eq_univ_of_forall fun _ i _ => isEmptyElim i,inputEvent_univ]

omit [IsDirectedOrder κ] in
theorem local_reindex (f : ι ≃ ρ) (ih : LocalTuple b a hb ha F ι) :
    LocalTuple b a hb ha F ρ := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : ι => Input) f.symm
  have π : MeasurePreserving e (inputs b a ρ) (inputs b a ι) :=
    ⟨e.measurable,Measure.pi_map_piCongrLeft f.symm (fun _ => law b a)⟩
  have ev (y : ρ → Input) (i : ι) : e y i = y (f i) := by
    obtain ⟨j,rfl⟩ := f.symm.surjective i
    rw [f.apply_symm_apply]
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Input) f.symm y j
  let s := tupleMotion b a hb ha ι
  let t := tupleMotion b a hb ha ρ
  have comm := rename_action π F.act s t (fun g y => by
    funext i
    change g⁻¹ • e y i = e _ i
    rw [ev,ev]
    rfl)
  refine ⟨ih.1.transfer (renameInput π A) comm,?_⟩
  intro c hc H hH
  have hd : Apart (c ∘ f) := fun _ _ ne => hc (f.injective.ne ne)
  have eq : e ⁻¹' rectangle (c ∘ f) = rectangle c := by
    ext y
    constructor
    · intro h j _
      obtain ⟨i,rfl⟩ := f.surjective j
      have k := h i trivial
      rwa [ev] at k
    intro h i _
    rw [ev]
    exact h _ trivial
  exact (ih.2 _ hd H (fun i => hH (f i))).transfer (renameInput π A)
    (by rw [rename_test π (rectangle_meas _),eq]) comm (rename_old F π s t)

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
