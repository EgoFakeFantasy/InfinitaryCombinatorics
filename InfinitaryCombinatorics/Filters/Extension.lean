/- Adapted from EgoFakeFantasy/PCFAlephOmega4 (1425aaf), Apache-2.0.
   Local module paths; see docs/PCF.md. -/
import InfinitaryCombinatorics.PCF.IdealProduct

/-! Ultrafilter extensions of proper ideals and the resulting test for
eventual truth. Neither result uses stationary sets. -/
namespace PcfProject
universe u

theorem exists_ultrafilterDual_ideal_extending
    {I : Type u}
    (J0 : Ideal I)
    (hProper : J0.IsProper) :
    exists J : Ideal I, J.IsUltrafilterDual /\ Ideal.Le J0 J := by
  obtain ⟨J, hUltra, hLe, _hEmpty⟩ :=
    exists_ultrafilterDual_ideal_extending_family
      J0 (fun _ : Empty => fun _ => False) (by
        intro s
        have hs : s = ∅ := by
          ext i
          exact Empty.elim i
        subst s
        have hUnion : finitePredicateUnion
            (fun _ : Empty => fun _ : I => False) ∅ =
            (fun _ : I => False) := by
          funext i
          simp [finitePredicateUnion]
        rw [hUnion]
        rw [Ideal.extendBy_isProper_iff_not_eventually]
        exact hProper.not_eventually_false)
  exact ⟨J, hUltra, hLe⟩

theorem Ideal.eventually_iff_forall_ultrafilterDual_extension
    {I : Type u}
    (J0 : Ideal I)
    (P : I -> Prop) :
    J0.Eventually P ↔
      forall J : Ideal I, J.IsUltrafilterDual ->
        Ideal.Le J0 J -> J.Eventually P := by
  constructor
  · intro hEventually J _hUltra hLe
    exact hLe _ hEventually
  · intro hAll
    by_contra hNotEventually
    have hExtendedProper : (J0.extendBy P).IsProper :=
      (Ideal.extendBy_isProper_iff_not_eventually J0 P).mpr hNotEventually
    obtain ⟨J, hUltra, hLe⟩ :=
      exists_ultrafilterDual_ideal_extending
        (J0.extendBy P) hExtendedProper
    have hBaseLe : Ideal.Le J0 J :=
      Ideal.le_trans (J0.le_extendBy P) hLe
    have hPSmall : J.Small P :=
      hLe P (J0.generator_small_in_extendBy P)
    have hNotJEventually : ¬ J.Eventually P :=
      (hUltra.small_iff_not_eventually P).mp hPSmall
    exact hNotJEventually (hAll J hUltra hBaseLe)

end PcfProject
