import Formalizations.UniversalNull.DataBoth
import Formalizations.UniversalNull.SplitExchange
import Formalizations.UniversalNull.ProductFixedInputs

/-! The unit-coordinate action and the disjoint-sum reassociation.
All maps are complete on arbitrary random events. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Birth
open scoped InfinitaryCombinatorics.Forcing
variable {Z : Type u} [TopologicalSpace Z] {I J K : Type}

open MassOp

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})



theorem unit_compress (α : Dynamics M) (c : Compresses (law b a) α) :
    Compresses (law b a) (α.append (tupleMotion b a hb ha Unit)) := by
  let e := (single_law b a).symm singleEquiv
  exact (compression_diagonal b a hb ha α c).transfer (renameInput e M)
    (rename_action e α _ _ (fun _ _ => rfl))

variable (I J : Type) [Fintype I] [Fintype J]

def splitIso (M : Type u) [CompleteBooleanAlgebra M] :
    Extension (inputs b a (I ⊕ J)) M ≃o
      Extension (inputs b a J) (Extension (inputs b a I) M) :=
  (renameInput (join_preserving (I := I) (J := J) b a) M).trans
    (flatten (inputs b a I) (inputs b a J) M).symm

theorem splitIso_eq (v : Extension (inputs b a (I ⊕ J)) M) :
    splitIso b a I J M v = splitTuple M b a I J v := rfl

theorem split_action (α : Dynamics M) (g : Move) (v : Extension (inputs b a (I ⊕ J)) M) :
    splitTuple M b a I J ((α.append (tupleMotion b a hb ha (I ⊕ J))).map g v) =
      ((α.append (tupleMotion b a hb ha I)).append (tupleMotion b a hb ha J)).map g
        (splitTuple M b a I J v) := by
  let s := tupleMotion b a hb ha I
  let t := tupleMotion b a hb ha J
  let r := tupleMotion b a hb ha (I ⊕ J)
  have e := rename_action (join_preserving (I := I) (J := J) b a) α r (s.pair t)
    (fun k y => by funext i; cases i <;> rfl) g v
  apply (flatten _ _ M).injective
  rw [flatten_action,← splitIso_eq,← splitIso_eq]
  simp only [splitIso,OrderIso.trans_apply,OrderIso.apply_symm_apply]
  exact e

theorem split_fixed (α : Dynamics M)
    (k : CompleteLatticeHom N (Extension (inputs b a (I ⊕ J)) M))
    (h : ∀ v, v ∈ range k ↔ ∀ g, (α.append (tupleMotion b a hb ha _)).map g v = v)
    (x : Extension (inputs b a J) (Extension (inputs b a I) M)) :
    x ∈ range ((splitTuple M b a I J).comp k) ↔
      ∀ g, ((α.append (tupleMotion b a hb ha I)).append (tupleMotion b a hb ha J)).map g x = x := by
  constructor
  · rintro ⟨y,rfl⟩ g
    rw [CompleteLatticeHom.comp_apply,← split_action,(h _).mp (mem_range_self y) g]
  obtain ⟨v,rfl⟩ := (splitIso b a I J M).surjective x
  intro hv
  rw [splitIso_eq] at hv
  have p : v ∈ range k := (h v).mpr fun g =>
    (splitIso b a I J M).injective ((split_action b a hb ha I J α g v).trans (hv g))
  obtain ⟨y,rfl⟩ := p
  exact ⟨y,rfl⟩

variable {I J} {F G : Type} [Fintype F] [Fintype G]

theorem pick_id (v : Extension (inputs b a I) M) :
    pickInputs b a (Function.Embedding.refl I) M v = v := by
  apply (present _ M).injective
  unfold pickInputs
  rw [changeInput_eq]
  obtain ⟨E,m,e⟩ := event_rep _ (present _ M v)
  rw [← e,rekey_eq]
  rfl

theorem pick_id_hom (I : Type) [Fintype I] (M : Type u) [CompleteBooleanAlgebra M] :
    pickInputs b a (Function.Embedding.refl I) M = CompleteLatticeHom.id _ :=
  CompleteLatticeHom.ext (pick_id b a)

theorem split_pick (f : F ↪ G) (d : I ↪ J) (v : Extension (inputs b a (F ⊕ I)) M) :
    splitTuple M b a G J (pickInputs b a (f.sumMap d) M v) =
      pickInputs b a d _ (rebase _ (pickInputs b a f M) (splitTuple M b a F I v)) := by
  apply (flatten _ _ M).injective
  unfold pickInputs
  rw [flatten_inputs]
  apply (present _ M).injective
  rw [split_eq,changeInput_eq,changeInput_eq,split_eq]
  obtain ⟨E,m,e⟩ := event_rep _ (present _ M v)
  rw [← e,rekey_eq,rekey_eq,rekey_eq,rekey_eq]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun z => ?_
  have eq : (joinInputs G J z.2) ∘ (f.sumMap d) =
      joinInputs F I (z.2.1 ∘ f,z.2.2 ∘ d) := by
    funext i
    cases i <;> rfl
  exact congrArg (fun t => (z.1,t) ∈ E) eq

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
