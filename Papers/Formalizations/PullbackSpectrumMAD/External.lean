import Formalizations.PullbackSpectrumMAD.Separated
import Formalizations.PullbackSpectrumMAD.SupportIteration

namespace PullbackSpectrumMAD
open Set Cardinal Filter
open scoped Cardinal

theorem allIndexS_of_spectrum {X : Type} (W : SpectrumWitness X) : AllIndexS := by
  intro μ hμ hc hcf
  obtain ⟨D,hD,hP,hQ⟩ := W.maxima μ hμ.le hc.le
  apply indexS_of_P_profile (fun a n => W.r.π n a) hμ D hD ?_ ?_
  · change Order.succ μ ≤ #(AllHits W.r D)
    rw [hP,spectrumF,ite_eq_left ⟨hμ,hcf⟩]
  · intro E hE
    change #(AllHits W.r E) ≤ spectrumF (#E)
    exact (Cardinal.mk_le_mk_of_subset (allHits_subset_infiniteHits W.r E)).trans (W.upper E hE)

theorem spectrum_iff_allIndexS : HasSpectrum ℕ ↔ AllIndexS := by
  constructor
  · rintro ⟨W⟩
    exact allIndexS_of_spectrum W
  · exact spectrum_nat_of_allIndexS

theorem allIndexS_of_allADS (h : AllIndexADS) : AllIndexS :=
  fun μ hm hc hf => by
    obtain ⟨e,he⟩ := h μ hm hc hf
    exact indexS_of_ADS e he

/-- External inner-model interface. Its one premise is the Jensen–Steel
successor-correct square core model plus Matet's square*→ADS implication.
The deep inner-model theorem is not asserted as a Lean axiom; the rest of
the proof is the checked index/tower construction. -/
theorem woodin_lower_interface (HasWoodinInnerModel : Prop)
    (JensenSteelMatet : ¬ HasWoodinInnerModel → AllIndexADS) :
    ¬ HasSpectrum ℕ → HasWoodinInnerModel := by
  intro h
  by_contra hn
  exact h (spectrum_nat_of_allIndexS (allIndexS_of_allADS (JensenSteelMatet hn)))

theorem spectrum_and_separated_under_core_ADS (HasWoodinInnerModel : Prop)
    (JensenSteelMatet : ¬ HasWoodinInnerModel → AllIndexADS)
    (hNo : ¬ HasWoodinInnerModel) :
    ∃ W : SpectrumWitness ℕ,
      (∀ μ : Cardinal, ℵ₀<μ → μ<𝔠 → μ.ord.cof=ℵ₀ → SeparatedAt W.r μ) ∧
      (∀ n, W.r.f n = (fixedANat : ℕ→ℕ)^[n] ∘ fixedBNat ∘
        (fixedANat.symm : ℕ→ℕ)^[n]) ∧
      Set.image fixedANat '' W.A = W.A :=
  spectrum_separated_of_allADS (JensenSteelMatet hNo)

/-- The actual countable-coordinate consequence of two-cardinal Chang
reflection. The model-theoretic Chang theorem and its forcing consistency
upper bound are explicit external inputs, not new axioms. -/
def ChangForCountableMaps (lam μ : Cardinal.{0}) : Prop :=
  ∀ (I L : Type), #I=lam → #L=μ → ∀ t : I→ℕ→L,
    ∃ D : Set L, #D≤ℵ₀ ∧ ℵ₀ < #{i : I | ∀ n : ℕ, t i n∈D}

theorem compression_of_changForMaps {lam μ : Cardinal.{0}} (h : ChangForCountableMaps lam μ) :
    Compression lam μ := by
  classical
  intro I L hI hL z hz
  have hex (i : I) : Nonempty (ℕ ≃ z i) :=
    Cardinal.eq.mp (Cardinal.mk_nat.trans (hz i).symm)
  let e (i : I) := Classical.choice (hex i)
  let t (i : I) (n : ℕ) := (e i n).val
  obtain ⟨D,hD,hi⟩ := h I L hI hL t
  refine ⟨D,hD,hi.trans_le (Cardinal.mk_le_mk_of_subset ?_)⟩
  intro i hi x hx
  let y : z i := ⟨x,hx⟩
  obtain ⟨n,hn⟩ := (e i).surjective y
  simpa [t,hn] using hi n

theorem first_jump_no_spectrum
    (hc : Order.succ (Cardinal.aleph Ordinal.omega0 : Cardinal.{0}) ≤ 𝔠)
    (hCP : Compression.{0} (Order.succ (Cardinal.aleph Ordinal.omega0)) (Cardinal.aleph Ordinal.omega0)) :
    ¬ HasSpectrum ℕ := by
  intro h
  have hμ : ℵ₀ < Cardinal.aleph Ordinal.omega0 := Cardinal.aleph0_lt_aleph.mpr Ordinal.omega0_pos
  have hf : (Cardinal.aleph Ordinal.omega0 : Cardinal).ord.cof=ℵ₀ := by
    rw [Cardinal.ord_aleph,Ordinal.cof_omega Ordinal.isSuccLimit_omega0,Ordinal.cof_omega0]
  have hI := (spectrum_iff_allIndexS.mp h) _ hμ ((Order.lt_succ _).trans_le hc) hf
  exact (indexS_alephOmega_iff_not_compression.mp hI) hCP

theorem chang_no_spectrum
    (hc : Order.succ (Cardinal.aleph Ordinal.omega0 : Cardinal.{0}) ≤ 𝔠)
    (hChang : ChangForCountableMaps (Order.succ (Cardinal.aleph Ordinal.omega0)) (Cardinal.aleph Ordinal.omega0)) :
    ¬ HasSpectrum ℕ :=
  first_jump_no_spectrum hc (compression_of_changForMaps hChang)

theorem infHits_iff_infinite {L I : Type} (t : I→ℕ→L) (i : I) (D : Set L) :
    InfHits t i D ↔ {n | t i n∈D}.Infinite := by
  constructor
  · intro h hf
    obtain ⟨M,hM⟩ := hf.bddAbove
    obtain ⟨n,hn,he⟩ := h (M+1)
    have hh := hM he
    omega
  · exact infinite_to_infHits

/-- Theorem F reverse direction, for the actual MAD family from A (or any
witness of the same profile), with true coordinate semantics. A free
ultrafilter and any infinite hyperinteger give the displayed hypotheses. -/
theorem SpectrumWitness.coordinate_return (W : SpectrumWitness ℕ)
    {U : Filter ℕ} [U.NeBot] {h : ℕ→ℕ} (hH : ∀ k, ∀ᶠ m in U, k≤h m)
    {θ : Cardinal} (hθ : ℵ₀≤θ) (hc : θ≤𝔠) :
    (∀ T : ℕ→Set W.A, (∀ᶠ m in U, #(T m)≤θ) →
      #{a | CoordinateCapture U Subtype.val (fun m => W.r.f (h m)) T a}≤spectrumF θ) ∧
    ∃ D : Set W.A, #D=θ ∧
      #{a | CoordinateCapture U Subtype.val (fun m => W.r.f (h m)) (fun _ => D) a}=spectrumF θ := by
  apply coordinate_profile_max (f:=W.r.f) (π:=fun a n => W.r.π n a)
    hθ (hc.trans_eq W.card.symm) ?_ ?_ ?_ hH ?_ ?_
  · intro a b hn
    exact W.mad.2.1.2 _ a.property _ b.property (fun e => hn (Subtype.ext e))
  · exact fun a n => W.r.infinite n a
  · exact fun a n => W.r.contained n a
  · intro D hD
    have he : {a | InfHits (fun a n => W.r.π n a) a D} = InfiniteHits W.r D := by
      ext a
      change InfHits (fun a n => W.r.π n a) a D ↔ {n | W.r.π n a ∈ D}.Infinite
      exact infHits_iff_infinite _ _ _
    rw [he]
    exact W.upper D hD
  · obtain ⟨D,hD,hP,_⟩ := W.maxima θ hθ hc
    exact ⟨D,hD,hP.symm.le⟩

/-- Theorem F forward direction at all singular jump cardinals; it assumes
one actual coordinate map g and exactly the constant-test bounds and
possibly varying lower test, not pointwise reconstruction of the old rows. -/
theorem spectrum_from_coordinate_tests
    {A : Type} (family : A→Set ℕ) {U : Filter ℕ} (g : ℕ→ℕ→ℕ)
    (hcard : #A=𝔠)
    (hupper : ∀ D : Set A, ℵ₀≤#D →
      #{a | CoordinateCapture U family g (fun _ => D) a}≤spectrumF (#D))
    (hlower : ∀ μ : Cardinal, ℵ₀<μ → μ<𝔠 → μ.ord.cof=ℵ₀ →
      ∃ T : ℕ→Set A, (∀ᶠ m in U, #(T m)≤μ) ∧
        Order.succ μ≤#{a | CoordinateCapture U family g T a}) :
    HasSpectrum ℕ := by
  apply spectrum_nat_of_allIndexS
  intro μ hμ hc hf
  obtain ⟨T,ht,hT⟩ := hlower μ hμ hc hf
  exact indexS_of_coordinate_capture hμ (hc.le.trans_eq hcard.symm) hupper ht hT

/-- A single constant pool attains the profile for every proper filter and
every diverging coordinate at once. This makes the manuscript's quantifier
order explicit: the witness is chosen from W.maxima, before U and h. -/
theorem SpectrumWitness.coordinate_return_uniform (W : SpectrumWitness ℕ)
    {θ : Cardinal} (hθ : ℵ₀≤θ) (hc : θ≤𝔠) :
    ∃ D : Set W.A, #D=θ ∧
      ∀ (U : Filter ℕ), U.NeBot → ∀ (h : ℕ→ℕ),
        (∀ k, ∀ᶠ m in U, k≤h m) →
        #{a | CoordinateCapture U Subtype.val (fun m => W.r.f (h m)) (fun _ => D) a}
          = spectrumF θ := by
  obtain ⟨D,hD,hP,hQ⟩ := W.maxima θ hθ hc
  refine ⟨D,hD,?_⟩
  intro U hU h hH
  letI : U.NeBot := hU
  apply le_antisymm
  · exact (W.coordinate_return hH hθ hc).1 (fun _ => D)
      (Eventually.of_forall (fun _ => hD.le))
  · rw [← hP]
    refine Cardinal.mk_le_mk_of_subset (s := AllHits W.r D) ?_
    intro a ha
    apply Eventually.of_forall
    intro m
    exact (generatedIdeal_iff_support
      (fun b c hne => W.mad.2.1.2 _ b.property _ c.property (fun e => hne (Subtype.ext e)))
      (W.r.infinite (h m) a) (W.r.contained (h m) a)).mpr (ha (h m))

end PullbackSpectrumMAD
