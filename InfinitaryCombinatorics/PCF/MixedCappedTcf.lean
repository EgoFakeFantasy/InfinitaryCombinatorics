import InfinitaryCombinatorics.PCF.MixedCutTests

/-!
# Lifting a common true cofinality from capped sections to arbitrary joint laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X I : Type u} {D : Ideal I} {V : Ideal X}
  {Z : I → ℕ} {p : X → I} {h : X → ℕ}
  {τ : Cardinal.{u}} {a : I × ℕ → Cardinal.{u}}

/-- Ordinary progressivity is checked separately at the table, source,
and target. The conclusion gives a true scale even when V is not ultra. -/
theorem mixed_capped_tcf (hr : ∀ z, (a z).IsRegular)
    (hp : ∀ z, #(I × ℕ) < a z) (hi : ∀ z, #I < a z) (hx : ∀ z, #X < a z)
    (hv : V.IsProper) (hd : D.Le (V.pushforward p)) (hh : HeightDiverges V h)
    (ha : V.Eventually fun x => h x ≤ Z (p x))
    (hs : ∀ K : Ideal I, K.IsProper → D.Le K → ∀ g, HeightDiverges K g →
      (K.Eventually fun i => g i ≤ Z i) →
        HasTrueCofinality (frame (fun i => a (i,g i)) K) (length τ)) :
    HasTrueCofinality (frame (fun x => a (p x,h x)) V) (length τ) := by
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  refine (hB.readout_iff hr hp hx hv (fun x => (p x,h x))).mpr ⟨?_,?_⟩
  · apply capped_mixed_test (T := fun i r => (i,r) ∈ B τ) hd hh ha
    intro K hk he g hg hb
    exact ((hB.readout_iff hr hp hi hk (fun i => (i,g i))).mp
      (hs K hk he g hg hb)).1
  intro ν hν
  apply capped_mixed_test (T := fun i r => (i,r) ∉ B ν) hd hh ha
  intro K hk he g hg hb
  exact ((hB.readout_iff hr hp hi hk (fun i => (i,g i))).mp
    (hs K hk he g hg hb)).2 ν hν

end InfinitaryCombinatorics.PCF
