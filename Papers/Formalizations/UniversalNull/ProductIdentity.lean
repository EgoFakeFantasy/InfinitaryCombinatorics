import Formalizations.UniversalNull.ProductState

/-! The product row for one fixed extended state. Left and right
columns can use different input spaces. Only the source fixed
algebra needs a dense set of rectangles. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open MeasurableSpace MassOp

open Relative

variable {D A M N W : Type u} [CompleteBooleanAlgebra D] [CompleteBooleanAlgebra A]
    [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N] [CompleteBooleanAlgebra W]
    {f : CompleteLatticeHom D A} {g : CompleteLatticeHom D W} (c : Columns f g)
    (k : CompleteLatticeHom D M) (j : CompleteLatticeHom M N) (l : CompleteLatticeHom W N)
    {r : A → M} {p : Point M → A → ℝ≥0∞}
    {s : ProductBA f g → N} {q : Point N → ProductBA f g → ℝ≥0∞}

variable {S : Type u} [CompleteBooleanAlgebra S] {a : CompleteLatticeHom D S}
    (d : Columns a g)
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [CountablyGenerated Ω] [CountablyGenerated Λ] {μ : Measure Ω} {ν : Measure Λ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem mass_rectangle
    (u : CompleteLatticeHom S (Extension μ M))
    (U : CompleteLatticeHom (ProductBA a g) (Extension μ N))
    (left : ∀ v, U (d.left v) = rebase μ j (u v))
    (right : ∀ t, U (d.right t) = extend μ N (l t))
    {H : Set Ω} (mH : MeasurableSet H) (v : S) (t : W) :
    massAt μ H (U (d.left v ⊓ d.right t)) =
      (cutOp (l t)).run ((along j.toBoundedLatticeHom).run (massAt μ H (u v))) := by
  rw [InfHomClass.map_inf,left,right,mass_cut]
  unfold massAt
  rw [integrate_rebase μ M j mH]

theorem new_product (I : NameIntegral p) (K : NameIntegral q)
    (ext : ExtendsProduct c j l p q)
    (u : CompleteLatticeHom S (Extension μ A))
    (v : CompleteLatticeHom S (Extension ν M))
    (U : CompleteLatticeHom (ProductBA a g) (Extension μ (ProductBA f g)))
    (V : CompleteLatticeHom (ProductBA a g) (Extension ν N))
    (ul : ∀ z, U (d.left z) = rebase μ c.left (u z))
    (ur : ∀ t, U (d.right t) = extend μ _ (c.right t))
    (vl : ∀ z, V (d.left z) = rebase ν j (v z))
    (vr : ∀ t, V (d.right t) = extend ν N (l t))
    {H : Set Ω} (mH : MeasurableSet H) {T : Set Λ} (mT : MeasurableSet T)
    (old : ∀ z, I.massOp.run (massAt μ H (u z)) = massAt ν T (v z)) (x : ProductBA a g) :
    K.massOp.run (massAt μ H (U x)) = massAt ν T (V x) := by
  apply dense_identity K U.toBoundedLatticeHom V H mT (rectangles d)
    (rect_bottom d) (rect_top d) (rect_inter d) (rect_dense d) _ x
  rintro _ ⟨z,t,rfl⟩
  change K.massOp.run (massAt μ H (U (d.left z ⊓ d.right t))) = _
  rw [mass_rectangle c.left c.right d u U ul ur mH,mass_rectangle j l d v V vl vr mT]
  rw [cut_integral I K c.left j (c.right t) (l t) (fun a => ext a t)
    (integrate_cont _ _ _ _) ENNReal.one_ne_top (mass_bound H (u z)),old]

theorem input_rectangles {b : CompleteLatticeHom D M} (e : Columns b g)
    (m : Extension μ M) (t : W) :
    rebase μ e.left m ⊓ extend μ (ProductBA b g) (e.right t) = ⊥ ↔
      m ⊓ extend μ M (b (project g t)) = ⊥ := by
  rw [finite_rectangles μ e,inf_comm (project _ m),project_inf_eq_bot,inf_comm m]
  rfl

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
