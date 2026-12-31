import Formalizations.UniversalNull.NullTests
import Formalizations.UniversalNull.NullLimit

/-! Passing the same list, code and promises to the completion of a
directed union. There is no preferred first stage. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
open Relative
variable {i : CompleteLatticeHom M N} {H : ℕ → ℕ → N}

variable {μ : Measure Bits}
variable {κ : Type u} [Preorder κ] [IsDirectedOrder κ]
    {B C : κ → Type u} [∀ i, CompleteBooleanAlgebra (B i)] [∀ i, CompleteBooleanAlgebra (C i)]
    {E : BooleanChain B} {F : BooleanChain C} (D : ChainMap E F)
    {L : Type u} (p : ∀ i, L → NullHull μ (B i)) (d : ∀ i, Digits (C i))

theorem Digits.ext {a b : Digits M} (h : ∀ j n, a.val j n = b.val j n) : a = b := by
  cases a; cases b
  congr
  exact funext fun j => funext (h j)

theorem NullHull.ext {a b : NullHull μ M} (h : ∀ j n W, a.val j n W = b.val j n W) :
    a = b := by
  cases a; cases b
  congr
  exact funext fun j => funext fun n => funext (h j n)

theorem BooleanChain.constant_value (E : BooleanChain B) (v : ∀ j, B j)
    (h : ∀ {i j} (l : i ≤ j), E.step l (v i) = v j) (s t : κ) :
    E.into s (v s) = E.into t (v t) := by
  obtain ⟨k,a,b⟩ := exists_ge_ge s t
  rw [← E.into_old a,← E.into_old b,h a,h b]

theorem null_threads
    (pe : ∀ {i j} (h : i ≤ j) r, (p i r).up (E.step h) = p j r)
    (de : ∀ {i j} (h : i ≤ j), (d i).up (F.step h) = d j)
    (ht : ∀ i, NullTests (D.atStage i) (p i) (d i)) (s : κ) :
    ∃ P : L → NullHull μ E.limit, ∃ z : Digits F.limit, NullTests D.induced P z ∧
      (∀ i r, (p i r).up (E.into i) = P r) ∧ ∀ i, (d i).up (F.into i) = z := by
  let P (r) := (p s r).up (E.into s)
  let z := (d s).up (F.into s)
  have pk (i r) : (p i r).up (E.into i) = P r := by
    apply NullHull.ext
    intro j n W
    exact E.constant_value (fun k => (p k r).val j n W)
      (fun h => congrArg (fun q => q.val j n W) (pe h r)) i s
  have dk (i) : (d i).up (F.into i) = z := by
    apply Digits.ext
    intro j n
    exact F.constant_value (fun k => (d k).val j n)
      (fun h => congrArg (fun q => q.val j n) (de h)) i s
  refine ⟨P,z,⟨?_,?_⟩,pk,dk⟩
  · apply often_limit D (fun i => (d i).above) _ _ (fun i => (ht i).unbounded)
    intro i j n
    rw [Digits.above_up,dk]
  intro r
  apply often_limit D (fun i => (p i r).cover (D.atStage i) (d i)) _ _ (fun i => (ht i).list r)
  intro i j n
  rw [(p i r).cover_up _ _ _ _ _ (fun t => (D.induced_old i t).symm),pk,dk]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
