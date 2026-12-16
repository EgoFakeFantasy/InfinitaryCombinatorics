import InfinitaryCombinatorics.PCF.AllSlotReaders

/-!
# Preserving a signed test on a joint law without disintegration
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {X I : Type u} {D : Ideal I} {V : Ideal X}
  {Z : I → ℕ} {p : X → I} {h : X → ℕ}
  {τ : Cardinal.{u}} {a : I × ℕ → Cardinal.{u}}

/-- The conclusion is for the original V. The auxiliary graph may
depend on the one failing test; it need not support V. -/
theorem capped_mixed_test {T : I → ℕ → Prop}
    (hd : D.Le (V.pushforward p)) (hh : HeightDiverges V h)
    (ha : V.Eventually fun x => h x ≤ Z (p x))
    (hs : ∀ K : Ideal I, K.IsProper → D.Le K → ∀ g, HeightDiverges K g →
      (K.Eventually fun i => g i ≤ Z i) → K.Eventually fun i => T i (g i)) :
    V.Eventually fun x => T (p x) (h x) := by
  classical
  by_contra hb
  obtain ⟨U,hu,hv,hf⟩ :=
    (SetIdeal.positive_iff_ultra V {x | ¬ T (p x) (h x)}).mp hb
  let g (i : I) := Nat.findGreatest (fun r => ¬ T i r) (Z i)
  have aux : U.Eventually fun x => h x ≤ g (p x) ∧ ¬ T (p x) (g (p x)) := by
    apply U.eventually_mono (U.eventually_and
      (show U.Eventually fun x => h x ≤ Z (p x) from hv _ ha) hf)
    intro x hx
    exact ⟨Nat.le_findGreatest (P := fun r => ¬ T (p x) r) hx.1 hx.2,
      Nat.findGreatest_spec (P := fun r => ¬ T (p x) r) hx.1 hx.2⟩
  have hg : HeightDiverges (U.pushforward p) g := by
    intro m
    apply U.eventually_mono (U.eventually_and aux
      (show U.Eventually fun x => m < h x from hv _ (hh m)))
    exact fun _ hx => hx.2.trans_le hx.1.1
  have ht : U.Eventually fun x => T (p x) (g (p x)) :=
    hs _ (hu.1.pushforward p) (fun _ h' => hv _ (hd _ h')) g hg
      ((U.pushforward p).eventually_of_forall fun _ => Nat.findGreatest_le _)
  exact hu.1.not_eventually_false (U.eventually_mono (U.eventually_and aux ht)
    fun _ hx => hx.1.2 hx.2)

end InfinitaryCombinatorics.PCF
