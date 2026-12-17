import InfinitaryCombinatorics.PCF.Sh805.StationaryProjection

/-!
# Simultaneous escape at an original cut

A lower bound on *every* reading above an ideal is equivalent to
stationary simultaneous strict domination modulo the ideal itself.
For the Sh:805 cut this is eventual domination below the cut with a
bound allowed to depend on the local demand. A single large reading
would not give this conclusion.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {δ τ : Cardinal.{u}} {a : I → Cardinal.{u}}
  {s : I → Point δ} {F : Point τ → Section a} {e : Point δ}

/-- No change of ideal in the eventual comparison. Each inequality has
its own exceptional set, while all of them use a common scale index. -/
theorem stationary_escape_iff {K : Ideal I} (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i)
    (hf : ∀ v : Section a, PcfProject.Stationary {α | K.Eventually fun i => v i < F α i})
    (ζ : Cardinal.{u}) :
    (∀ U : Ideal I, U.IsUltrafilterDual → K.Le U →
      ∀ ν, HasTrueCofinality (frame a U) (length ν) → ζ ≤ ν) ↔
    ∀ H : Set (Section a), #H < ζ →
      PcfProject.Stationary {α | ∀ g ∈ H, K.Eventually fun i => g i < F α i} := by
  constructor
  · intro hc H hs
    have hle : (belowIdeal a ζ).Le K := by
      intro Z hZ
      by_contra hn
      obtain ⟨U,hu,hku,he⟩ := (SetIdeal.positive_iff_ultra K {i | Z i}).mp hn
      obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed hr hu
      exact (hc U hu hku ν ht).not_gt ((cofBelow_iff a ht ζ).mp
        (hZ U hu fun h => (hu.small_iff_not_eventually Z).mp h he))
    obtain ⟨v,hv⟩ := progressive_directed hr hp ζ H hs (fun g => g.val)
    refine PcfProject.stationary_mono ?_ (hf v)
    intro α hα g hg
    have hb : K.Eventually (fun i => g i < v i) :=
      K.eventually_mono (hle _ (hv ⟨g,hg⟩)) fun _ h => lt_of_not_ge h.2
    exact K.eventually_mono (K.eventually_and hb hα) fun _ h => h.1.trans h.2
  intro hc U hu hku ν ht
  by_contra! hn
  obtain ⟨w⟩ := ht.hasScaleWitness
  let d : Point ν → Section a := w.seq
  obtain ⟨α,hα⟩ := stationary_nonempty
    (hc (range d) (mk_range_le.trans_lt ((mk_ord_toType ν).trans_lt hn)))
  obtain ⟨b,hb⟩ := w.cofinal (F α)
  exact hu.isProper.not_eventually_false (U.eventually_mono
    (U.eventually_and (hku _ (hα (d b) (mem_range_self b))) hb) fun _ h => h.1.not_ge h.2)

/-- Supports may be arbitrarily large in the ambient type; progressivity
is only required on the chosen subset itself. -/
theorem StationaryProjection.local_high_iff (p : StationaryProjection s F e)
    {X : Set I} (hx : X ⊆ {i | e < s i}) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i : X, #X < a i.val) (K : Ideal X) (ζ : Cardinal.{u}) :
    (∀ U : Ideal X, U.IsUltrafilterDual → K.Le U →
      ∀ ν, HasTrueCofinality (frame (fun i : X => a i.val) U) (length ν) → ζ ≤ ν) ↔
    ∀ H : Set (Section (fun i : X => a i.val)), #H < ζ →
      PcfProject.Stationary {α | ∀ g ∈ H, K.Eventually fun i => g i < F α i.val} := by
  apply stationary_escape_iff (a := fun i : X => a i.val) (F := fun α i => F α i.val)
    (fun i => hr i.val) hp
  intro v
  refine PcfProject.stationary_mono ?_ (p X hx v)
  exact fun _ h => K.eventually_of_forall h

/-- On the original ambient product it suffices that the comparison
ideal ignores the initial stations. -/
theorem StationaryProjection.high_iff (p : StationaryProjection s F e)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {K : Ideal I} (hk : K.Eventually fun i => e < s i) (ζ : Cardinal.{u}) :
    (∀ U : Ideal I, U.IsUltrafilterDual → K.Le U →
      ∀ ν, HasTrueCofinality (frame a U) (length ν) → ζ ≤ ν) ↔
    ∀ H : Set (Section a), #H < ζ →
      PcfProject.Stationary {α | ∀ g ∈ H, K.Eventually fun i => g i < F α i} := by
  apply stationary_escape_iff hr hp
  intro v
  refine PcfProject.stationary_mono ?_ (p _ Subset.rfl (fun i => v i.val))
  exact fun _ h => K.eventually_mono hk fun i hi => h ⟨i,hi⟩

section Cut

variable {b : Point δ → Cardinal.{u}} {G : Point τ → Section b}
  {X : Set (Point δ)} {i : Point δ} {U : Ideal (Point δ)}

theorem CutLaw.le_cutWindow (h : CutLaw X i U) (hi : ∃ t, t < i) :
    (cutWindow (X ∩ Iio i) i hi).Le U := by
  rintro Z ⟨t,ht,hZ⟩
  exact U.subset_small (U.eventually_and h.sites (h.finalSeg t ht))
    fun j hj hz => hZ j hz.1 hz.2 hj

/-- At every later cut and for every source X the same fixed scale reads
the lower threshold in both directions. The final bound t may depend on
g. No properness or cofinality restriction on the cut is needed. -/
theorem StationaryProjection.cut_high_iff (p : StationaryProjection id G e)
    (hr : ∀ j, (b j).IsRegular) (hb : ∀ j, δ < b j)
    (hi : e < i) (X : Set (Point δ)) (ζ : Cardinal.{u}) :
    (∀ U : Ideal (Point δ), CutLaw X i U →
      ∀ ν, HasTrueCofinality (frame b U) (length ν) → ζ ≤ ν) ↔
    ∀ H : Set (Section b), #H < ζ →
      PcfProject.Stationary {α | ∀ g ∈ H, ∃ t < i,
        ∀ j ∈ X, j < i → t < j → g j < G α j} := by
  let K := cutWindow (X ∩ Iio i) i ⟨e,hi⟩
  have hk : K.Eventually fun j => e < id j := ⟨e,hi,fun _ _ h hn => hn h⟩
  have h := p.high_iff hr (fun j => (mk_ord_toType δ).trans_lt (hb j)) hk ζ
  constructor
  · intro hu H hs
    refine PcfProject.stationary_mono ?_ (h.mp (fun U hv hl =>
      hu U (cutWindow.law hv hl Subset.rfl).1) H hs)
    intro α hα g hg
    obtain ⟨t,ht,hg'⟩ := hα g hg
    exact ⟨t,ht,fun j hj hji htj => not_not.mp (hg' j ⟨hj,hji⟩ htj)⟩
  intro hc U hu
  refine h.mpr ?_ U hu.ultra (hu.le_cutWindow _)
  intro H hs
  refine PcfProject.stationary_mono ?_ (hc H hs)
  intro α hα g hg
  obtain ⟨t,ht,hg'⟩ := hα g hg
  exact ⟨t,ht,fun j hj htj hn => hn (hg' j hj.1 hj.2 htj)⟩

end Cut

end InfinitaryCombinatorics.PCF
