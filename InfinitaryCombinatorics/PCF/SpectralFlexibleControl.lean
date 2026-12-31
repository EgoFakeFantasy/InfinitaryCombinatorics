import InfinitaryCombinatorics.PCF.SpectralFlexibleSelection
import InfinitaryCombinatorics.PCF.SpectralGapTail

/-!
# Filtering only paid edges

Use the common read on the original progressive family. No restriction
or re-flattening of the local moves is necessary.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {C : X → Set X}

/-- A light graph of support reductions on the whole spectrum pays
for its closure, without prior transfer on its lower vertices. -/
theorem FlexibleRoute.control (route : FlexibleRoute a b (fun y x => x ∈ C y))
    (hr : ∀ i, (a i).IsRegular) (prog : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (hb : ∀ x, Possible a (b x))
    (all : ∀ ν, Possible a ν → ν ∈ range b) (inj : Function.Injective b)
    (sep : SeparatedRanks b) (light : LightIncidence b C) :
    ∃ R, FlexibleRoute a b R ∧ RouteControl a b R := by
  classical
  choose V hv using fun y => progressive_generator hr prog (hb y)
  obtain ⟨e,read⟩ := sep.read_progressive hr prog hi inj hb hv
  obtain ⟨W, vis, h⟩ := light.control_filter hr prog hb all inj sep hv e read
  exact ⟨_, route.select hr prog hv vis, h⟩

end InfinitaryCombinatorics.PCF
