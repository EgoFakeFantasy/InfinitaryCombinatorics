import InfinitaryCombinatorics.PCF.IncreasingTrace
import InfinitaryCombinatorics.PCF.FrechetSpectrum

/-!
# Simultaneous Fréchet traces of countably many products

The horizontal ultrafilter and the cofinalities are given.
For each product count only the realized labels *strictly below*
the selected lower endpoint. All products are traced on one
strictly increasing sequence, in any prescribed large set.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} [LinearOrder I] [WellFoundedLT I]
  {U : Ideal I} {E : Set I} {X : Type v} [Countable X]
  {a : X → I → Cardinal.{u}} {B : X → Cardinal.{u} → Set I}
  {l b : X → Cardinal.{u}}

/-- An exact trace for each product with countable lower spectrum,
and the prescribed two-sided estimate for the remaining ones. -/
theorem synchronized_frechet_trace (hr : ∀ x i, (a x i).IsRegular)
    (hp : ∀ x i, #I < a x i) (hB : ∀ x ν, Generates (a x) ν (B x ν))
    (hu : U.IsUltrafilterDual) (hne : ∀ i, U ≠ Ideal.excludePoint i)
    (he : U.Eventually E)
    (ht : ∀ x, HasTrueCofinality (frame (a x) U) (length (b x)))
    (hle : ∀ x, l x ≤ b x)
    (hc : ∀ x, {ν | ν < l x ∧ OnSupport (a x) E ν}.Countable) :
    ∃ e : ℕ → I, StrictMono e ∧ (∀ m, e m ∈ E) ∧
      ∀ x, SpectralTrace (a x) ((Ideal.finiteSet ℕ).pushforward e) (l x) (b x) := by
  classical
  let R (x : X) := {ν | ν < l x ∧ OnSupport (a x) E ν}
  letI : ∀ x, Countable (R x) := fun x => (hc x).to_subtype
  let Y := X ⊕ (Σ x, R x)
  let P : Y → I → Prop := Sum.elim (fun x => B x (b x))
    (fun z i => i ∉ B z.1 z.2.val)
  have hP : ∀ y, U.Eventually (P y) := by
    rintro (x|⟨x,ν,hν,_⟩)
    · exact (hu.small_or_compl_small _).resolve_left
        (ultra_generator (hr x) (hp x) (hB x _) hu (ht x))
    · have h := positive_threshold (a x) hu (ht x)
        (Order.succ_le_of_lt (hν.trans_le (hle x))) _ (hB x ν).small
      exact U.subset_small h fun _ hi => not_not.mp hi
  obtain ⟨e,hm,hE,hp'⟩ := increasing_trace hu hne he P hP
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hk : K.IsProper := Ideal.finiteSet_isProper.pushforward _
  have he' : K.Eventually E := (Ideal.finiteSet ℕ).eventually_of_forall hE
  refine ⟨e,hm,hE,fun x => spectralTrace_of_tests (hr x) (hp x) (hB x)
    hk he' (hp' (.inl x)) ?_⟩
  intro ν hν hs
  have hh : K.Eventually (fun i => i ∉ B x ν) := hp' (.inr ⟨x,ν,hν,hs⟩)
  exact K.subset_small hh fun _ hi hn => hn hi

end InfinitaryCombinatorics.PCF
