import InfinitaryCombinatorics.PCF.TailImage

/-!
# Delete all generators over an inactive tail in one step

Compactness is used in the original product. Simply taking
the intersection of arbitrarily many large sets would not work.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

/-- Keep away from every higher-address generator, and also from
the one possible terminal value of an earlier address just above
the cut base. -/
def pruneSites (B : Cardinal.{u} → Set (Point δ)) (T : Set (Point δ))
    (ρ₀ τ : Cardinal.{u}) (a : Point δ → Cardinal.{u}) : Set (Point δ) :=
  {x | (∀ t ∈ T, x ∉ B (a t)) ∧ (ρ₀ < τ → x ∉ B ρ₀)}

theorem JechSystem.prune (hB : JechSystem a B) (hr : ∀ j, (a j).IsRegular)
    (hp : ∀ j, #(Point δ) < a j) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame a U) (length τ)) (hT : T ⊆ B τ)
    (hno : ¬ OnSupport a T τ) (ρ₀ : Cardinal.{u}) :
    U.Eventually (pruneSites B T ρ₀ τ a) := by
  classical
  have h1 : U.Eventually fun x => ∀ t ∈ T, x ∉ B (a t) := by
    by_contra hn
    apply hno
    apply hB.compress hr hp (S := {x | ¬ ∀ t ∈ T, x ∉ B (a t)})
      ⟨U,hu,hn,ht⟩ hT
    intro j hj
    by_contra! h
    exact hj h
  apply U.eventually_and h1
  by_cases hl : ρ₀ < τ
  · have hn := (hu.eventually_or_eventually_not (B ρ₀)).resolve_left
      (fun h => hl.not_ge (hB.tcf_le_of_mem hu ht h))
    exact U.eventually_mono hn fun _ hx _ => hx
  exact U.eventually_of_forall fun _ h => (hl h).elim

theorem pruneSites.excludes (hr : ∀ j, (a j).IsRegular)
    (hp : ∀ j, #(Point δ) < a j) (hB : JechSystem a B)
    {ρ₀ : Cardinal.{u}} (hu : U.IsUltrafilterDual)
    (he : U.Eventually (pruneSites B T ρ₀ τ a))
    (ht : HasTrueCofinality (frame a U) (length ν)) (hlt : ν < τ) :
    ν ≠ ρ₀ ∧ ∀ t ∈ T, a t ≠ ν := by
  have hn := ultra_generator hr hp (hB.generates ν) hu ht
  constructor
  · rintro rfl
    exact hn (U.subset_small he fun j hj hm => hm.2 hlt hj)
  intro t ht' hν
  exact hn (U.subset_small he fun j hj hm => hm.1 t ht' (hν.symm ▸ hj))


end InfinitaryCombinatorics.PCF
