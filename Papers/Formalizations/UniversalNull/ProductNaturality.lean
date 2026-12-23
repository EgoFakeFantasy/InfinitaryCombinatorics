import Formalizations.UniversalNull.ProductReadings

/-! Naturality on all events of the product. Equality on the two
columns extends by completeness and density of the full rectangles. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open Relative
open scoped InfinitaryCombinatorics.Forcing
section
variable {R W M N : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
    [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
    {f : CompleteLatticeHom R M} {k : CompleteLatticeHom R N} {g : CompleteLatticeHom R W}
    (c : Columns f g) (d : Columns k g)
    (i : CompleteLatticeHom M N) (hi : Function.Injective i) (e : ∀ t, i (f t) = k t)

theorem carry_rebase {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : Extension μ M) :
    rebase μ (carry c d i hi e) (rebase μ c.left v) = rebase μ d.left (rebase μ i v) := by
  have p : (carry c d i hi e).comp c.left = d.left.comp i :=
    CompleteLatticeHom.ext (carry_left c d i hi e)
  rw [rebase_comp,rebase_comp,p]

end

open KeyFiltration DiagonalDensity Birth MassOp
variable {I J F G : Type}
variable {b : Measure Bool} [IsProbabilityMeasure b] {a : Measure ℕ} [IsProbabilityMeasure a]
    {hb : ∀ i, 0 < b {i}} {ha : ∀ i, 0 < a {i}}
    {Y : Type u} [CompleteBooleanAlgebra Y]
    {A U : ∀ F : Type, [PinSet F] → Type u}
    [∀ F [PinSet F], CompleteBooleanAlgebra (A F)]
    [∀ F [PinSet F], CompleteBooleanAlgebra (U F)]

variable {S : SamplerFrame b a hb ha Y A U}
variable {R W : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
variable (P : ProductRoot S R W)

variable [PinSet F] [PinSet G] [PinSet I] [PinSet J]

theorem ProductRoot.new_pin (x : P.newU F) :
    P.newRead F J (P.newRow (inLeft F J) x) = extend _ _ (P.newPin F x) := by
  have eq : (P.newRead F J).comp (P.newRow (inLeft F J)) =
      (extend (inputs b a J) _).comp (P.newPin F) := by
    apply rectangle_ext (P.rowCol F)
    · intro z
      simp only [CompleteLatticeHom.comp_apply,newRow,newPin,carry_left,read_left,
        S.pin,rebase_comm]
    intro w
    simp only [CompleteLatticeHom.comp_apply,newRow,newPin,carry_right,read_right]
  exact DFunLike.congr_fun eq x

theorem ProductRoot.new_extra (x : P.newU J) :
    P.newRead F J (P.newRow (inRight F J) x) =
      rebase _ (P.newGround F) (P.newSample J x) := by
  have eq : (P.newRead F J).comp (P.newRow (inRight F J)) =
      (rebase _ (P.newGround F)).comp (P.newSample J) := by
    apply rectangle_ext (P.rowCol J)
    · intro z
      simp only [CompleteLatticeHom.comp_apply,newRow,newGround,carry_left,read_left,
        sample_left,S.extra]
      exact (carry_rebase P.baseCol (P.posCol F) (S.ground F) (S.ground_inj F) (fun _ => rfl) _ _).symm
    intro w
    simp only [CompleteLatticeHom.comp_apply,newRow,newGround,carry_right,read_right,
      sample_right,rebase_comm]
    exact congrArg (extend _ _) (carry_right P.baseCol (P.posCol F) (S.ground F)
      (S.ground_inj F) (fun _ => rfl) w).symm
  exact DFunLike.congr_fun eq x

theorem ProductRoot.new_pick (f : I ↪ J) (x : P.newU I) :
    pickInputs b a f _ (P.newSample I x) = P.newSample J (P.newRow f x) := by
  have eq : (pickInputs b a f _).comp (P.newSample I) =
      (P.newSample J).comp (P.newRow f) := by
    apply rectangle_ext (P.rowCol I)
    · intro z
      simp only [CompleteLatticeHom.comp_apply,newRow,carry_left,sample_left,pick_lift,S.pick]
    intro w
    simp only [CompleteLatticeHom.comp_apply,newRow,carry_right,sample_right,pick_base]
  exact DFunLike.congr_fun eq x

theorem ProductRoot.new_natural (f : F ↪ G) (d : I ↪ J) (x : P.newU (F ⊕ I)) :
    P.newRead G J (P.newRow (f.sumMap d) x) =
      rebase _ (P.newPos f) (pickInputs b a d _ (P.newRead F I x)) := by
  have eq : (P.newRead G J).comp (P.newRow (f.sumMap d)) =
      (rebase _ (P.newPos f)).comp ((pickInputs b a d _).comp (P.newRead F I)) := by
    apply rectangle_ext (P.rowCol (F ⊕ I))
    · intro z
      simp only [CompleteLatticeHom.comp_apply,newRow,newPos,carry_left,read_left,pick_lift,
        S.natural,carry_rebase]
    intro w
    simp only [CompleteLatticeHom.comp_apply,newRow,newPos,carry_right,read_right,pick_base,
      rebase_comm]
  exact DFunLike.congr_fun eq x

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
