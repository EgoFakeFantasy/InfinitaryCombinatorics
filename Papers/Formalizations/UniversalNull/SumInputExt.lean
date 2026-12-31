import Formalizations.UniversalNull.DiagonalReadings

/-! A complete map on an arbitrary joint event is determined by the
two blocks. This uses countable generation of the event sigma algebra
and does not assert order density of rectangles. -/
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


variable {F : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype F]

theorem pick_comp (f : I ↪ J) (g : J ↪ K) (v : Extension (inputs b a I) M) :
    pickInputs b a g M (pickInputs b a f M v) = pickInputs b a (f.trans g) M v := by
  apply (present _ M).injective
  unfold pickInputs
  rw [changeInput_eq,changeInput_eq,changeInput_eq]
  obtain ⟨E,m,e⟩ := event_rep _ (present _ M v)
  rw [← e,rekey_eq,rekey_eq,rekey_eq]
  rfl

theorem sum_ext (f g : CompleteLatticeHom (Extension (inputs b a (I ⊕ J)) M) N)
    (l : ∀ v, f (pickInputs b a (inLeft I J) _ v) = g (pickInputs b a (inLeft I J) _ v))
    (r : ∀ v, f (pickInputs b a (inRight I J) _ v) = g (pickInputs b a (inRight I J) _ v)) :
    f = g := by
  let e := splitIso b a I J M
  have h : f.comp (asComplete e.symm) = g.comp (asComplete e.symm) := by
    apply random_ext
    · intro v
      have k : e.symm (extend _ _ v) = pickInputs b a (inLeft I J) M v :=
        e.symm_apply_eq.mpr (split_prefix _ _ _ _ _ v).symm
      rw [CompleteLatticeHom.comp_apply,CompleteLatticeHom.comp_apply,asComplete_apply,k,l]
    intro H m
    have k : e.symm (inputEvent _ _ H) =
        pickInputs b a (inRight I J) M (inputEvent _ _ H) := by
      apply e.symm_apply_eq.mpr
      change _ = splitTuple M b a I J _
      rw [split_extra,rebase_test _ m]
    rw [CompleteLatticeHom.comp_apply,CompleteLatticeHom.comp_apply,asComplete_apply,k,r]
  apply CompleteLatticeHom.ext
  intro v
  obtain ⟨z,rfl⟩ := e.symm.surjective v
  exact DFunLike.congr_fun h z

theorem pick_swap_left (F J : Type) [Fintype F] [Fintype J] (v : Extension (inputs b a I) M) :
    pickInputs b a (swapHead I F J).toEmbedding M (pickInputs b a (inLeft I (F ⊕ J)) M v) =
    pickInputs b a (inRight F (I ⊕ J)) M (pickInputs b a (inLeft I J) M v) := by
  rw [pick_comp,pick_comp]
  rfl

theorem pick_swap_mid (I J : Type) [Fintype I] [Fintype J] (v : Extension (inputs b a F) M) :
    pickInputs b a (swapHead I F J).toEmbedding M
      (pickInputs b a (inRight I (F ⊕ J)) M (pickInputs b a (inLeft F J) M v)) =
    pickInputs b a (inLeft F (I ⊕ J)) M v := by
  rw [pick_comp,pick_comp]
  rfl

theorem pick_swap_end (I F : Type) [Fintype I] [Fintype F] (v : Extension (inputs b a J) M) :
    pickInputs b a (swapHead I F J).toEmbedding M
      (pickInputs b a (inRight I (F ⊕ J)) M (pickInputs b a (inRight F J) M v)) =
    pickInputs b a (inRight F (I ⊕ J)) M (pickInputs b a (inRight I J) M v) := by
  rw [pick_comp,pick_comp,pick_comp]
  rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
