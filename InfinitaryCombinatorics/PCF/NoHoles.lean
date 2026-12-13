import InfinitaryCombinatorics.PCF.Transfer

/-! No holes above the power of the index set. The proof truncates a
scale, takes an exact bound in the closed product, and reads off its
cofinality profile. Adapted from PCFAlephOmega4, PcfNoHoles. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} [Infinite I] {a : I → Cardinal.{u}}

theorem no_holes_indexed (hr : ∀ i, (a i).IsRegular)
    (hmin : ∀ i, #I < a i)
    (hclosed : ∀ i (ρ : Cardinal.{u}), ρ.IsRegular → 2 ^ #I < ρ → ρ ≤ a i → ρ ∈ range a)
    {theta mu : Cardinal.{u}} (hTheta : theta.IsRegular)
    (hp : 2 ^ #I < theta) (hThetaMu : theta ≤ mu) (hm : Possible a mu) :
    Possible a theta := by
  classical
  obtain ⟨_, J, hu, ht⟩ := hm
  obtain ⟨s⟩ := ht.hasScaleWitness
  let embed : theta.ord.ToType -> mu.ord.ToType := fun alpha =>
    Ordinal.ToType.mk ⟨((Ordinal.ToType.mk).symm alpha).1, by
      have hLt : ((Ordinal.ToType.mk).symm alpha).1 < theta.ord :=
        ((Ordinal.ToType.mk).symm alpha).2
      exact hLt.trans_le (Cardinal.ord_le_ord.mpr hThetaMu)⟩
  have hEmbed : StrictMono embed := by
    intro alpha beta hab
    apply (Ordinal.ToType.mk).strictMono
    exact (Ordinal.ToType.mk).symm.strictMono hab
  let d : Point theta → Section a := fun α => s.seq (embed α)
  have inc : ∀ {α β}, α < β → (frame a J).eventuallyPointwiseLt (d α) (d β) :=
    fun {_ _} h => ultra_strict hu (s.increasing (hEmbed h)).2
  obtain ⟨f, hf⟩ := exact_bound hTheta hp d inc
  have hi := aleph0_le_mk I
  have hk := hi.trans (cantor #I).le
  have hpow : ((2 : Cardinal.{u}) ^ #I) ^ #I < theta := by
    rw [← power_mul, mul_eq_self hi]
    exact hp
  have hprof := hf.profile_large hu hTheta inc (aleph0_pos.trans_le hk) hpow
  have hmem (i) (hi : 2 ^ #I < profile f i) : profile f i ∈ range a :=
    hclosed i _ ⟨(hk.trans hi.le), (Order.cof_ord_cof (Cut f i)).ge⟩ hi (profile_le f i)
  let p : I → I := fun i =>
    if h : 2 ^ #I < profile f i then Classical.choose (hmem i h) else i
  have he : J.Eventually fun i => a (p i) = profile f i := by
    refine J.eventually_mono hprof fun i hi => ?_
    simpa only [p, dif_pos hi] using Classical.choose_spec (hmem i hi)
  obtain ⟨t⟩ := hf.transfer hTheta inc p hr hmin he
  have hv := hu.pushforward p
  exact ⟨hTheta, _, hv, tcf_of_scale a hTheta (t.toScale hv.isProper)⟩

set_option linter.unusedVariables false in
theorem no_holes_above_power (ha : Function.Injective a) (hr : ∀ i, (a i).IsRegular)
    (hmin : ∀ i, #I < a i)
    (hclosed : ∀ i (ρ : Cardinal.{u}), ρ.IsRegular → 2 ^ #I < ρ → ρ ≤ a i → ρ ∈ range a)
    {theta mu : Cardinal.{u}} (hTheta : theta.IsRegular)
    (hp : 2 ^ #I < theta) (hThetaMu : theta ≤ mu) (hm : Possible a mu) :
    Possible a theta :=
  no_holes_indexed hr hmin hclosed hTheta hp hThetaMu hm

end InfinitaryCombinatorics.PCF
