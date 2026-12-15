import InfinitaryCombinatorics.PCF.DiagonalCovering
import InfinitaryCombinatorics.PCF.CompleteSpectrum
import InfinitaryCombinatorics.PCF.ClubRepresentation

/-!
# Normal spectra and generator tests

Eisworth, *Covering numbers and pcf theory*, Definition 4.4 and the
discussion before Lemma 4.5. We use the ideal definition of membership
and prove equivalence to positivity of any generator in the normal
closure of the actual lower threshold ideal.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {κ τ : Cardinal.{u}} {a : Point κ → Cardinal.{u}}
  {J : Ideal (Point κ)} {S : Set (Point κ)}

/-- A true cofinality of this particular enumeration modulo some
proper normal ideal. -/
def NormalPossible (a : Point κ → Cardinal.{u}) (τ : Cardinal.{u}) : Prop :=
  τ.IsRegular ∧ ∃ J : Ideal (Point κ), J.IsProper ∧ IsNormalIdeal J ∧
    HasTrueCofinality (frame a J) (length τ)

theorem NormalPossible.complete (h : NormalPossible a τ)
    (hk : κ.IsRegular) (hu : ℵ₀ < κ) : CompletePossible a κ τ := by
  obtain ⟨ht,J,hj,hn,h⟩ := h
  exact ⟨ht,J,hj,hn.complete hk hu,h⟩

theorem below_le_of_tcf {I : Type u} {b : I → Cardinal.{u}} {K : Ideal I}
    (hr : ∀ i, (b i).IsRegular) (ht : τ.IsRegular)
    (h : HasTrueCofinality (frame b K) (length τ)) : Ideal.Le (belowIdeal b τ) K := by
  intro Z hZ
  by_contra hn
  obtain ⟨U,hu,hl,he⟩ := (SetIdeal.positive_iff_ultra K {i | Z i}).mp hn
  obtain ⟨s⟩ := strict_scale_of_tcf hr h ht
  have hU := tcf_of_scale b ht ((s.withLargerIdeal U hl).toScale hu.isProper)
  exact (lt_irrefl τ) ((cofBelow_iff b hU τ).mp
    (hZ U hu (fun hsmall => (hu.small_iff_not_eventually Z).mp hsmall he)))

/-- On any proper extension of the lower threshold ideal,
concentration on the matching generator gives a true cofinality for
that very ideal, not merely for a further extension. -/
theorem Generates.tcf_of_eventually {I : Type u} {b : I → Cardinal.{u}}
    {K : Ideal I} {B : Set I} (h : Generates b τ B)
    (hr : ∀ i, (b i).IsRegular) (hp : ∀ i, #I < b i)
    (hj : K.IsProper) (hle : Ideal.Le (belowIdeal b τ) K) (he : K.Eventually (· ∈ B)) :
    τ.IsRegular ∧ HasTrueCofinality (frame b K) (length τ) := by
  obtain ⟨U,hU,hl⟩ := exists_ultrafilterDual_ideal_extending _ hj
  obtain ⟨ν,hν,hu⟩ := ultra_tcf_indexed hr hU
  have hpos : ¬ U.Small (· ∈ B) := fun hn =>
    (hU.small_iff_not_eventually B.Mem).mp hn (hl _ he)
  have hub := Order.lt_succ_iff.mp ((cofBelow_iff b hu _).mp (h.small U hU hpos))
  have hge : τ ≤ ν := by
    by_contra! ht
    obtain ⟨E,hE⟩ := progressive_generator hr hp (show Possible b ν from ⟨hν,U,hU,hu⟩)
    have hsmall := below_mono b (Order.succ_le_of_lt ht) E.Mem hE.small
    exact ultra_generator hr hp hE hU hu (hl E.Mem (hle E.Mem hsmall))
  obtain rfl := le_antisymm hub hge
  obtain ⟨s⟩ := (carries_iff hr hp hν B).mpr h.small
  exact ⟨hν,tcf_of_scale b hν ((s.withLargerIdeal K (localize_le hle he)).toScale hj)⟩

theorem Generates.tcf_iff {I : Type u} {b : I → Cardinal.{u}}
    {K : Ideal I} {B : Set I} (h : Generates b τ B)
    (hr : ∀ i, (b i).IsRegular) (hp : ∀ i, #I < b i) (hj : K.IsProper) :
    τ.IsRegular ∧ HasTrueCofinality (frame b K) (length τ) ↔
      Ideal.Le (belowIdeal b τ) K ∧ K.Eventually (· ∈ B) :=
  ⟨fun ht => ⟨below_le_of_tcf hr ht.1 ht.2,h.eventually_of_tcf hr hp ht.1 ht.2⟩,
   fun he => h.tcf_of_eventually hr hp hj he.1 he.2⟩

/-- The threshold proof does not need a prescribed generating
sequence, nor a separate assumption that τ is possible. -/
theorem Generates.normalPossible_iff (h : Generates a τ S)
    (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i) :
    NormalPossible a τ ↔ ¬ (normalHull hk hu (belowIdeal a τ)).Small (· ∈ S) := by
  have hp' (i) : #(Point κ) < a i := (mk_ord_toType _).trans_lt (hp i)
  constructor
  · rintro ⟨ht,J,hj,hn,htcf⟩ hs
    have hS := (normalHull_le hk hu hn).mpr (below_le_of_tcf hr ht htcf) _ hs
    have he := h.eventually_of_tcf hr hp' ht htcf
    exact hj (J.subset_small (J.union_small hS he) fun i _ => or_iff_not_imp_left.mpr id)
  · intro hs
    let K := normalHull hk hu (belowIdeal a τ)
    have hj := (K.localize_isProper_iff (· ∈ S)).mpr hs
    have he : (K.localize (· ∈ S)).Eventually (· ∈ S) := K.subset_small K.empty_small fun _ h => h.1 h.2
    obtain ⟨hτ,ht⟩ := h.tcf_of_eventually hr hp' hj
      (Ideal.le_trans (le_normalHull hk hu _) (K.le_localize (· ∈ S))) he
    exact ⟨hτ,_,hj,(normalHull_normal hk hu _).localize S,ht⟩

/-- The generator test for a chosen generating sequence. Its indices
are ordinary possible cofinalities, not just the normal ones. -/
theorem normalPossible_iff_generators (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i)
    {B : ∀ ν, Possible a ν → Set (Point κ)} (hB : ∀ ν h, Generates a ν (B ν h)) :
    NormalPossible a τ ↔ ∃ h : Possible a τ, ¬ (normalHull hk hu (belowIdeal a τ)).Small (· ∈ (B τ h)) := by
  constructor
  · intro h
    have he := (h.complete hk hu).possible hr
    exact ⟨he,((hB τ he).normalPossible_iff hk hu hr hp).mp h⟩
  · rintro ⟨h,hh⟩
    exact ((hB τ h).normalPossible_iff hk hu hr hp).mpr hh

/-- A nonstationary perturbation of a sequence does not change the
normal spectrum. The witnessing ideal itself is retained. -/
theorem NormalPossible.congr {b : Point κ → Cardinal.{u}} (h : NormalPossible a τ)
    (ha : ∀ i, (a i).IsRegular) (hb : ∀ i, (b i).IsRegular)
    (hns : Nonstationary {i | a i ≠ b i}) : NormalPossible b τ := by
  obtain ⟨ht,J,hj,hn,h⟩ := h
  exact ⟨ht,J,hj,hn,tcf_of_eventual_eq ha hb hj ht (hn.2 _ hns) h⟩

end InfinitaryCombinatorics.PCF
