import Formalizations.UniversalNull.ExchangeColumns
import Formalizations.UniversalNull.SamplerArrow

/-! Extension of a reading by a common fixed input. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u

open MeasurableSpace
variable {Ω Γ Δ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ] [MeasurableSpace Δ]
    [CountablyGenerated Ω] [CountablyGenerated Γ] [CountablyGenerated Δ]
    {A B : Type u} [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra B]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {γ : Measure Γ} [IsProbabilityMeasure γ]
    {δ : Measure Δ} [IsProbabilityMeasure δ]


variable (η : Measure Γ) [IsProbabilityMeasure η] {M N : Type u}
    [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]
    (i : CompleteLatticeHom A (Extension μ B))

def crossColumn : CompleteLatticeHom (Extension η A) (Extension μ (Extension η B)) :=
  (CompleteLatticeHom.OrderIso.toCompleteLatticeHom (exchange μ η B)).comp (rebase η i)

theorem cross_eq (v : Extension η A) :
    crossColumn η i v = exchange μ η B (rebase η i v) := rfl

theorem cross_inj (h : Function.Injective i) : Function.Injective (crossColumn η i) :=
  (exchange μ η B).injective.comp (rebase_inj η i h)

theorem cross_old (x : A) :
    crossColumn η i (extend η A x) = rebase μ (extend η B) (i x) := by
  rw [cross_eq,rebase_comm,exchange_first]

theorem cross_pin (p : CompleteLatticeHom M A) (q : CompleteLatticeHom M B)
    (e : ∀ x, i (p x) = extend μ B (q x)) (v : Extension η M) :
    crossColumn η i (rebase η p v) = extend μ _ (rebase η q v) := by
  have h : i.comp p = (extend μ B).comp q := CompleteLatticeHom.ext e
  rw [cross_eq,rebase_comp,h,← rebase_comp,exchange_second]

theorem cross_lift (j : CompleteLatticeHom M (Extension μ N))
    (p : CompleteLatticeHom M A) (q : CompleteLatticeHom N B)
    (e : ∀ x, i (p x) = rebase μ q (j x)) (v : Extension η M) :
    crossColumn η i (rebase η p v) = rebase μ (rebase η q) (crossColumn η j v) := by
  have h : i.comp p = (rebase μ q).comp j := CompleteLatticeHom.ext e
  rw [cross_eq,cross_eq,rebase_comp,h,← rebase_comp,exchange_natural]

theorem cross_motion (α : Dynamics B) (s : Motion Move Ω μ)
    (h : ∀ x, x ∈ range i ↔ ∀ g, (α.append s).map g x = x)
    (v : Extension μ (Extension η B)) :
    v ∈ range (crossColumn η i) ↔
      ∀ g, ((α.append (fixedMotion Move η)).append s).map g v = v := by
  obtain ⟨w,rfl⟩ := (exchange μ η B).surjective v
  have l : exchange μ η B w ∈ range (crossColumn η i) ↔ w ∈ range (rebase η i) := by
    exact ⟨fun ⟨x,hx⟩ => ⟨x,(exchange μ η B).injective hx⟩,
      fun ⟨x,hx⟩ => ⟨x,congrArg (exchange μ η B) hx⟩⟩
  rw [l,rebase_fixed η (α.append s).map i h]
  exact forall_congr' fun g => by rw [← exchange_action,(exchange μ η B).injective.eq_iff]; rfl

theorem cross_inputs (j : CompleteLatticeHom M (Extension δ N))
    (p : CompleteLatticeHom M A) (q : CompleteLatticeHom N B)
    {k : Ω → Δ} (m : Measurable k) (n : QuasiMeasurePreserving k μ δ)
    (e : ∀ x, i (p x) = rebase μ q (changeInput m n N (j x))) (v : Extension η M) :
    crossColumn η i (rebase η p v) =
      rebase μ (rebase η q) (changeInput m n _ (crossColumn η j v)) := by
  rw [cross_lift η i ((changeInput m n N).comp j) p q e,cross_eq,cross_eq,common_rekey]

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
