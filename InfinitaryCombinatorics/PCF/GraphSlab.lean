import InfinitaryCombinatorics.PCF.EdgeClub

/-!
# Graph tests are exact on a slab

The graphs must be tested on every ultrafilter extension of the
site ideal. Failure at a generator or its complement supplies an
actual graph, without any assumption that an arbitrary ultrafilter
on the slab is itself supported by a graph.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I A : Type u} {a : A → Cardinal.{u}} {r : I → ℕ → A}
  {K : Ideal I} {B : Cardinal.{u} → Set A} {d : I → ℕ} {τ : Cardinal.{u}}

theorem heightSlab.tcf_of_graphs (hr : ∀ x, (a x).IsRegular) (hp : ∀ x, #A < a x)
    (hk : K.IsProper) (hB : JechSystem a B)
    (ht : ∀ V : Ideal I, V.IsUltrafilterDual → K.Le V →
      ∀ g, (V.Eventually fun i => d i ≤ g i) →
        HasTrueCofinality (frame a (heightLaw V r g)) (length τ)) :
    HasTrueCofinality (frame a (heightSlab K r d)) (length τ) := by
  apply ((hB.generates τ).tcf_of_eventually hr hp (heightSlab.proper hk) _ _).2
  · apply hB.below_of_avoids hr hp
    intro ν hn
    by_contra h
    obtain ⟨V,g,hv,hl,hg,he⟩ := heightSlab.select h
    exact hn.not_ge (hB.tcf_le_of_mem (hv.pushforward (fun i => r i (g i)))
      (ht V hv hl g hg) he)
  by_contra h
  obtain ⟨V,g,hv,hl,hg,he⟩ := heightSlab.select (Z := (B τ)ᶜ) h
  exact ultra_generator hr hp (hB.generates _) (hv.pushforward (fun i => r i (g i)))
    (ht V hv hl g hg) ((heightLaw V r g).subset_small he fun _ hb hh => hh hb)

end InfinitaryCombinatorics.PCF
