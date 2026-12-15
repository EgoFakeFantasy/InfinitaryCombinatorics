import InfinitaryCombinatorics.PCF.GraphLocalization

/-!
# Stability of the label of a sum

The outer law is not required to be uniform, or even small. All
coordinates here live in one fixed progressive product. We use both
directions of the generator test, not monotonicity of tcf in factors.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {A X : Type u} {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {D : Ideal X} {V : X → Ideal A} {τ : Cardinal.{u}}

theorem JechSystem.tcf_le_of_mem {U : Ideal A} {ν : Cardinal.{u}}
    (hB : JechSystem a B)
    (hu : U.IsUltrafilterDual) (ht : HasTrueCofinality (frame a U) (length τ))
    (he : U.Eventually (B ν)) : τ ≤ ν := by
  apply Order.lt_succ_iff.mp
  apply (cofBelow_iff _ ht _).mp
  exact (hB.generates ν).small _ hu
    (fun hs => hu.not_small_and_compl_small _ ⟨hs,he⟩)

/-- Eventually constant inner labels are preserved by every sum. -/
theorem JechSystem.tcf_sum_of_eventually (hB : JechSystem a B)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #A < a i)
    (hd : D.IsUltrafilterDual) (hv : ∀ x, (V x).IsUltrafilterDual)
    (hc : D.Eventually fun x => HasTrueCofinality (frame a (V x)) (length τ)) :
    HasTrueCofinality (frame a (D.fubini V)) (length τ) := by
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed hr (hd.fubini V hv)
  have h₁ : ν ≤ τ :=
    hB.tcf_le_of_mem (hd.fubini V hv) ht (D.eventually_mono hc fun x hx =>
      ((hv x).small_or_compl_small _).resolve_left
        (ultra_generator hr hp (hB.generates _) (hv x) hx))
  have h₂ : τ ≤ ν := by
    have hν : D.Eventually fun x => (V x).Eventually (B ν) :=
      ((hd.fubini V hv).small_or_compl_small _).resolve_left
        (ultra_generator hr hp (hB.generates _) (hd.fubini V hv) ht)
    by_contra hn
    exact hd.1.not_eventually_false (D.eventually_mono (D.eventually_and hc hν)
      fun x hx => hn (hB.tcf_le_of_mem (hv x) hx.1 hx.2))
  exact le_antisymm h₁ h₂ ▸ ht

end InfinitaryCombinatorics.PCF
