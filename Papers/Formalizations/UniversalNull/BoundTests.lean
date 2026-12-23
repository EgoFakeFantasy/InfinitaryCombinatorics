import Formalizations.UniversalNull.BoundedCover

/-! Preservation with moving window bounds along random extensions,
relative products and directed unions. -/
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


variable {L : Type u} {P : L → BoundedHull M} {d : Digits N}

structure BoundTests (i : CompleteLatticeHom M N) (P : L → BoundedHull M)
    (d : Digits N) : Prop where
  unbounded : Often i d.above
  list : ∀ r, Often i ((P r).cover i d)

theorem bound_birth (a : Measure ℕ) [IsProbabilityMeasure a] (ha : ∀ n, 0 < a {n})
    (P : L → BoundedHull M) :
    ∃ d, BoundTests (Grove.base (extend a M)) P d := by
  obtain ⟨d,h⟩ := grove_digits a ha M
  exact ⟨d,d.above_often h,fun r => (P r).birth d h⟩

theorem BoundTests.points (h : BoundTests i P d) (x : ℕ → M) :
    i (⨆ r, (P r).shell.belongs x) ≤ ⨆ r, ((P r).bound.up i).limsup d (i ∘ x) := by
  rw [_root_.map_iSup]
  exact iSup_le fun r => le_iSup_of_le r ((P r).covered i d (h.list r) x)

theorem BoundTests.random (h : BoundTests i P d)
    {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (γ : Measure Ω) [IsProbabilityMeasure γ] :
    BoundTests (rebase γ i) (fun r => (P r).up (extend γ M)) (d.up (extend γ N)) := by
  constructor
  · simpa only [Digits.above_up] using h.unbounded.random γ d.above_dec
  intro r
  simpa only [(P r).cover_up i d _ _ _ (fun t => (rebase_comm γ i t).symm)] using
    (h.list r).random γ ((P r).cover_dec i d)

variable {R W : Type u} [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]
    {f : CompleteLatticeHom R M} {g : CompleteLatticeHom R W} {t : CompleteLatticeHom R N}

theorem BoundTests.product (h : BoundTests i P d) (c : Columns f g) (b : Columns t g)
    (hi : Function.Injective i) (e : ∀ v, i (f v) = t v) :
    BoundTests (carry c b i hi e) (fun r => (P r).up c.left) (d.up b.left) := by
  constructor
  · simpa only [Digits.above_up] using h.unbounded.product c b hi e
  intro r
  simpa only [(P r).cover_up i d c.left b.left (carry c b i hi e)
    (fun z => (carry_left c b i hi e z).symm)] using (h.list r).product c b hi e

variable {κ : Type u} [Preorder κ] [IsDirectedOrder κ]
    {B C : κ → Type u} [∀ i, CompleteBooleanAlgebra (B i)] [∀ i, CompleteBooleanAlgebra (C i)]
    {E : BooleanChain B} {F : BooleanChain C} (D : ChainMap E F)
    {L : Type u} (p : ∀ i, L → BoundedHull (B i)) (d : ∀ i, Digits (C i))

theorem bound_threads
    (pe : ∀ {i j} (h : i ≤ j) r, (p i r).up (E.step h) = p j r)
    (de : ∀ {i j} (h : i ≤ j), (d i).up (F.step h) = d j)
    (ht : ∀ i, BoundTests (D.atStage i) (p i) (d i)) (s : κ) :
    ∃ P : L → BoundedHull E.limit, ∃ z : Digits F.limit, BoundTests D.induced P z ∧
      (∀ i r, (p i r).up (E.into i) = P r) ∧ ∀ i, (d i).up (F.into i) = z := by
  let P (r) := (p s r).up (E.into s)
  let z := (d s).up (F.into s)
  have pk (i r) : (p i r).up (E.into i) = P r := by
    apply BoundedHull.ext
    · intro j n W
      exact E.constant_value (fun k => (p k r).shell.val j n W)
        (fun h => congrArg (fun q => q.shell.val j n W) (pe h r)) i s
    intro j W
    exact E.constant_value (fun k => (p k r).bound.allow j W)
      (fun h => congrArg (fun q => q.bound.allow j W) (pe h r)) i s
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
