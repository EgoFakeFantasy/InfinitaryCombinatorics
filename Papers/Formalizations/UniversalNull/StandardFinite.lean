import Formalizations.UniversalNull.ModelAdditivity

/-! Read internal injections as actual embeddings. For finite
sources the converse uses a graph constructed by adjoining one pair at
a time. No external functions of infinite domain are brought in. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal

variable (U : StandardWorld.{u})

abbrev StandardWorld.elements (A : U.model.Domain) := {x // U.model.mem x A}

theorem StandardWorld.embedding {A B} (e : U.atMost A B) :
    Nonempty (U.elements A ↪ U.elements B) := by
  obtain ⟨f,h,g⟩ := e
  choose b m p using fun i : U.elements A => h.2.2 _ i.property
  refine ⟨⟨fun i => ⟨b i,m i⟩,?_⟩⟩
  intro i j k
  have t : b i = b j := congrArg Subtype.val k
  exact Subtype.ext (g _ _ _ (p i) (t.symm ▸ p j))

theorem StandardWorld.finite_elements {A} (e : Finite_d U.pairing U.w A) :
    Finite (U.elements A) := by
  obtain ⟨n,m,g⟩ := e
  obtain ⟨n,rfl⟩ := U.ordinary_nat m
  have onto : Function.Surjective (fun i : Fin n =>
      (⟨U.nat i.val,U.lt_check i.isLt⟩ : U.elements (U.nat n))) := by
    intro i
    obtain ⟨j,h,t⟩ := U.check_cases i.property
    exact ⟨⟨j,h⟩,Subtype.ext t.symm⟩
  letI : Finite (U.elements (U.nat n)) := Finite.of_surjective _ onto
  obtain ⟨f⟩ := U.embedding g
  exact Finite.of_injective f f.injective

theorem StandardWorld.finite_set {α : Type*} [Finite α] (f : α → U.model.Domain) :
    ∃ H, ∀ x, U.model.mem x H ↔ ∃ i, x = f i := by
  classical
  letI := Fintype.ofFinite α
  suffices h : ∀ s : Finset α, ∃ H, ∀ x, U.model.mem x H ↔ ∃ i ∈ s, x = f i by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨U.E,fun x => by simp [U.windows.2.2.1 x]⟩
  | @insert i s _ ih =>
    obtain ⟨R,r⟩ := ih
    obtain ⟨H,b⟩ := KP.exists_insert U.kp R (f i)
    refine ⟨H,fun x => (b x).trans ?_⟩
    rw [r,or_comm]
    simp only [Finset.mem_insert,or_and_right,exists_or,exists_eq_left]

theorem StandardWorld.finite_bound {A B} [Finite (U.elements A)]
    (f : U.elements A ↪ U.elements B) : U.atMost A B := by
  choose p k using fun i : U.elements A => U.pairing.total i.val (f i).val
  obtain ⟨R,h⟩ := U.finite_set p
  have d (x y) : U.model.PairMember U.pairing x y R ↔
      ∃ i : U.elements A, x = i.val ∧ y = (f i).val := by
    constructor
    · rintro ⟨b,m,a⟩
      obtain ⟨i,rfl⟩ := (h _).mp a
      exact ⟨i,kpair_injective_l _ m (k i)⟩
    rintro ⟨i,rfl,rfl⟩
    exact ⟨p i,k i,(h _).mpr ⟨i,rfl⟩⟩
  refine ⟨R,⟨⟨?_,?_⟩,?_,?_⟩,?_⟩
  · intro t a
    obtain ⟨i,rfl⟩ := (h _).mp a
    exact ⟨_,_,k i⟩
  · intro x y z a b
    obtain ⟨i,rfl,rfl⟩ := (d x y).mp a
    obtain ⟨j,e,rfl⟩ := (d _ z).mp b
    rw [show i = j from Subtype.ext e]
  · intro x
    refine ⟨fun a => ⟨_,(d _ _).mpr ⟨⟨x,a⟩,rfl,rfl⟩⟩,?_⟩
    rintro ⟨y,p⟩
    obtain ⟨i,rfl,_⟩ := (d _ _).mp p
    exact i.property
  · intro x a
    exact ⟨_,(f ⟨x,a⟩).property,(d _ _).mpr ⟨⟨x,a⟩,rfl,rfl⟩⟩
  intro x y t a b
  obtain ⟨i,rfl,rfl⟩ := (d _ _).mp a
  obtain ⟨j,rfl,e⟩ := (d _ _).mp b
  exact congrArg Subtype.val (f.injective (Subtype.ext e))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
