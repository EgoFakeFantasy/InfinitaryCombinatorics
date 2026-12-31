import Formalizations.UniversalNull.FixedRectangleColumn
import Formalizations.UniversalNull.ProductDynamics

/-! For a finite tuple, identify the fixed algebra in the recomputed
random extension of a relative product. Both sides of the comparison
are the actual complete algebras. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
variable {D A W : Type u} [CompleteBooleanAlgebra D] [CompleteBooleanAlgebra A]
    [CompleteBooleanAlgebra W] {f : CompleteLatticeHom D A} {j : CompleteLatticeHom D W}
    (c : Columns f j) (α : Dynamics A)
open MeasurableSpace

theorem append_natural {M : Type u} [CompleteBooleanAlgebra M] {Ω : Type}
    [MeasurableSpace Ω] [CountablyGenerated Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (s : Motion Move Ω μ) (β : Dynamics M) (i : CompleteLatticeHom A M)
    (comm : ∀ g x, β.map g (i x) = i (α.map g x)) (g : Move) (x : Extension μ A) :
    (β.append s).map g (rebase μ i x) = rebase μ i ((α.append s).map g x) :=
  s.natural β.map α.map i comm g (present μ A x)

variable {S : Type u} [CompleteBooleanAlgebra S] {k : CompleteLatticeHom D S}
    (d : Columns k j) (β : Dynamics (ProductBA f j))
    {ι : Type} [Fintype ι]
variable (b : Measure Bool) [IsProbabilityMeasure b] (a : Measure ℕ) [IsProbabilityMeasure a]
    (hb : ∀ i, 0 < b {i}) (ha : ∀ i, 0 < a {i})


theorem fixed_product_inputs
    (comm : ∀ g x, β.map g (c.left x) = c.left (α.map g x))
    (fix : ∀ g w, β.map g (c.right w) = c.right w)
    (baseFix : ∀ g t, α.map g (f t) = f t) (comp : Compresses (law b a) α)
    (u : CompleteLatticeHom S (Extension (inputs b a ι) A)) (inj : Function.Injective u)
    (fixed : ∀ p, p ∈ range u ↔ ∀ g, (α.append (tupleMotion b a hb ha ι)).map g p = p)
    (overBase : ∀ x, u (k x) = extend _ A (f x)) :
    ∃ U : CompleteLatticeHom (ProductBA k j) (Extension (inputs b a ι) (ProductBA f j)),
      Function.Injective U ∧
      (∀ z, U (d.left z) = rebase _ c.left (u z)) ∧
      (∀ t, U (d.right t) = extend _ _ (c.right t)) ∧
      ∀ p, p ∈ range U ↔ ∀ g, (β.append (tupleMotion b a hb ha ι)).map g p = p := by
  let μ := inputs b a ι
  let s := tupleMotion b a hb ha ι
  let l := (rebase μ c.left).comp u
  let r := (extend μ (ProductBA f j)).comp c.right
  apply fixed_rectangle_column d l r (β.append s)
  · intro g z
    change (β.append s).map g (rebase μ c.left (u z)) = rebase μ c.left (u z)
    rw [append_natural α s β c.left comm]
    exact congrArg (rebase μ c.left) ((fixed _).mp ⟨z,rfl⟩ g)
  · intro g t
    change extend μ _ (β.map g (c.right t)) = extend μ _ (c.right t)
    rw [fix]
  · intro z t
    change rebase μ c.left (u z) ⊓ extend μ _ (c.right t) = ⊥ ↔ _
    rw [input_rectangles,compatible_rectangle,← overBase,← InfHomClass.map_inf]
    exact ⟨fun h => inj (h.trans (BotHomClass.map_bot _).symm),fun h => by
      rw [h,BotHomClass.map_bot]⟩
  intro p np hp
  obtain ⟨v,w,hv,n,z⟩ := finite_product_density c α b a hb ha β comm fix baseFix comp p np hp
  obtain ⟨t,rfl⟩ := (fixed _).mpr hv
  exact ⟨t,w,n,z⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
