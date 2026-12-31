import Formalizations.UniversalNull.LimsupHull
import Formalizations.UniversalNull.CaptureObstruction

/-! Lower half of the separation in the terminal Boolean algebra:
every family indexed by the ground labels, under an arbitrary
Boolean condition, is closed under union in the universal null ideal.
There is no restriction to probability codes from a previous stage. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal
variable {I : Type u} {s : CutLaw} {Q Q' Q'' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q'] [CompleteBooleanAlgebra Q'']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

variable {G : Routes I} {D : Diagram s G Q} {D' : Diagram s G Q'} {D'' : Diagram s G Q''}

variable {Ω : Type u} [LinearOrder Ω]

variable [WellFoundedLT Ω] [Nonempty Ω] [NoMaxOrder Ω]

variable {κ : Cardinal.{u}} (c : WideOrder Ω κ)

variable {p q r : Prep s Ω} {B D₀ : Completion (Joint s Ω)}
    {Y : Label.{u} → RealFamily (Completion (Joint s Ω))} {v : p.Q}

include c in
theorem WideOrder.universal_union (n : EnoughTables s κ)
    (h : ∀ i, (Y i).UniversallyNull B) :
    (RealFamily.union Y).UniversallyNull B := by
  intro u d
  apply RealFamily.null_of_no_escape u d
  intro t l e
  exact c.no_escape n (fun i => (h i).mono l) d e

include c in
theorem WideOrder.universal_union_of_embedding (n : EnoughTables s κ)
    {α : Type*} [Nonempty α] (i : α ↪ Label.{u})
    {Z : α → RealFamily (Completion (Joint s Ω))}
    (h : ∀ j, (Z j).UniversallyNull B) :
    (RealFamily.union Z).UniversallyNull B := by
  have w := Function.leftInverse_invFun i.injective
  intro u d
  obtain ⟨H,l,m⟩ := c.universal_union n
    (Y := Z ∘ Function.invFun i) (fun j => h _) u d
  refine ⟨H,l,fun y => le_trans (inf_le_inf_left _ ?_) (m y)⟩
  refine iSup_le fun j => le_iSup_of_le (i j) ?_
  simp only [Function.comp_apply,w j,le_refl]

theorem index_universal_union (s : CutLaw)
    (Z : Label.{u+1} → RealFamily (Completion (Joint s (IndexOrder.{u} s))))
    (v : Completion (Joint s (IndexOrder.{u} s)))
    (h : ∀ i, (Z i).UniversallyNull v) :
    (RealFamily.union Z).UniversallyNull v :=
  (index_wide s).universal_union (enough_tables s) h

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
