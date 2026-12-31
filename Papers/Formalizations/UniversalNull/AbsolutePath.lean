import Formalizations.UniversalNull.PathSeed
import Formalizations.UniversalNull.PathConstant
import Formalizations.UniversalNull.SamplerSize

/-! Every state on the two-element base lifts. The same path limit
construction yields the chain condition and size bound for the endpoint. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open TopologicalSpace

variable {M N : Type u} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra N]

open Cardinal

abbrev Absolute (f : CompleteLatticeHom M N) :=
  PathSquare (seed M) (seed N) (CompleteLatticeHom.id Seed) f

theorem Absolute.extend {f : CompleteLatticeHom M N} (h : Absolute f) (m : Charged M) :
    Charged N :=
  charged_iff.mpr (h.over (Classical.choice m.over_seed))

theorem absolute_of_over (m : Charged M) {f : CompleteLatticeHom M N}
    (i : Function.Injective f) (p : Over f) : Absolute f :=
  PathSquare.keep m.seed_inj i p (seed_nat f)

variable {κ : Type u} [LinearOrder κ] [WellFoundedLT κ] {B : κ → Type u}
    [∀ j, CompleteBooleanAlgebra (B j)] (E : BooleanChain B)
    (r : ∀ {i j} (h : i ≤ j), Absolute (E.step h)) (c : E.Continuous)
include r c

theorem BooleanChain.absolute (s : κ) : Absolute (E.into s) := by
  have p := E.fixed_path (fun j => seed (B j)) r c s
  rw [show (E.into s).comp (seed (B s)) = seed E.limit from
    CompleteLatticeHom.ext (seed_nat _)] at p
  exact p

theorem BooleanChain.charged (s : κ) (h : Charged (B s)) : Charged E.limit :=
  (E.absolute r c s).extend h

theorem BooleanChain.endpoint (s : κ) (h : Charged (B s))
    (small : #κ ≤ 𝔠) (t : ∀ i, #(B i) ≤ 𝔠) :
    Charged E.limit ∧ ChainCondition ℵ₁ E.limit ∧ #E.limit ≤ 𝔠 := by
  letI : Nonempty κ := ⟨s⟩
  have p := E.charged r c s h
  exact ⟨p,p.ccc,E.size small t p⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
