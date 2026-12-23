import Formalizations.UniversalNull.Synchronous
import Mathlib.MeasureTheory.Measure.Prod

/-! One moving input, English manuscript §6. The forcing-specific hypothesis
is simultaneous placement off a finite partition, stated independently of
the event being tested. The base uses its own filter of negligible exceptions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.DiagonalDensity

open MeasureTheory Filter Set Synchronous
open scoped MeasureTheory

variable {X Ω G ι τ : Type*} [MeasurableSpace X] [m : MeasurableSpace Ω]
  (L : Filter X) [CountableInterFilter L] (ν : Measure Ω) [IsProbabilityMeasure ν]
  (C : ι → Set Ω) (A : τ → ι → Set X) (T : G → X → X) (S : G → Ω → Ω)

/-- Each separate requirement can be positioned simultaneously with
the others and the original base event. Each move fixes its own cell. -/
def Placement (H : Set Ω) : Prop :=
  ∀ Q : Set X, MeasurableSet Q → (∃ᶠ x in L, x ∈ Q) →
    ∃ (n : ℕ) (d : Fin n → ι) (t : Fin n → τ),
      (⋃ i, C (d i)) = H ∧ Pairwise (fun i j => Disjoint (C (d i)) (C (d j))) ∧
      (∀ i, ∃ᶠ x in L, x ∈ A (t i) (d i)) ∧
      ∀ V : Fin n → Set X,
        (∀ i, MeasurableSet (V i)) → (∀ i, V i ⊆ A (t i) (d i)) →
        (∀ i, ∃ᶠ x in L, x ∈ V i) →
        ∃ g : Fin n → G, (∀ i, ∀ y ∈ C (d i), S (g i) y = y) ∧
          ∃ᶠ x in L, x ∈ Q ∧ ∀ i, T (g i) x ∈ V i

/-- A prefix replacement preserves conditional law on the chosen cell.
It need not preserve the probability of the whole space. -/
def Relocation : Prop :=
  ∀ t c d, ∃ g, (∀ x ∈ A t d, T g x ∈ A t c) ∧
    ∀ K, MeasurableSet K → average ν (S g ⁻¹' K) (C d) = average ν K (C c)

def sample (t : τ) : Set (X × Ω) := ⋃ c, A t c ×ˢ C c

variable {C A T S ν L}
variable {E : Set (X × Ω)}

theorem mass_measurable (hE : MeasurableSet E) {D : Set Ω} (hd : MeasurableSet D) :
    Measurable fun x => average ν (Prod.mk x ⁻¹' E) D := by
  exact (measurable_measure_prodMk_left (ν := ν) ((hd.preimage measurable_snd).inter hE)).ennreal_toReal.div_const _

omit [IsProbabilityMeasure ν] in
theorem mass_congr {K J : Set Ω} (h : K =ᵐ[ν] J) (D : Set Ω) :
    average ν K D = average ν J D := by
  unfold average
  congr 1
  apply measureReal_congr
  exact Filter.eventuallyEqSet_iff.mpr <|
    (Filter.eventuallyEqSet_iff.mp h).mono fun _ hy => and_congr Iff.rfl hy

theorem partition_bound {n : ℕ} {D : Fin n → Set Ω} {K : Set Ω}
    (hd : ∀ i, MeasurableSet (D i)) (hdp : ∀ i, 0 < ν.real (D i))
    (dis : Pairwise fun i j => Disjoint (D i) (D j)) {a : ℝ}
    (small : ∀ i, average ν K (D i) < a) (h : 0 < ν.real (⋃ i, D i)) :
    average ν K (⋃ i, D i) ≤ a := by
  apply (div_le_iff₀ h).mpr
  rw [iUnion_inter, measureReal_iUnion_fintype dis hd, Finset.mul_sum]
  exact (measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum fun i _ => ((div_lt_iff₀ (hdp i)).mp (small i)).le)

variable (hc : ∀ c, MeasurableSet (C c)) (pc : ∀ c, 0 < ν.real (C c))
  (ha : ∀ t c, MeasurableSet (A t c))
  (hE : MeasurableSet E)
  (inv : ∀ g, ∀ᶠ x in L, S g ⁻¹' (Prod.mk (T g x) ⁻¹' E) =ᵐ[ν] Prod.mk x ⁻¹' E)

include hc pc ha hE inv in
/-- The single-cylinder lower bound follows by excluding simultaneous
bad refinements. The threshold is uniform over all forest extensions. -/
theorem one_cell {H : Set Ω} (place : Placement L C A T S H)
    (mh : MeasurableSet H) (ph : 0 < ν.real H) {a : ℝ}
    (large : ∃ᶠ x in L, a < average ν (Prod.mk x ⁻¹' E) H) :
    ∃ t c, (∃ᶠ x in L, x ∈ A t c) ∧
      ∀ᶠ x in L, x ∈ A t c → a ≤ average ν (Prod.mk x ⁻¹' E) (C c) := by
  obtain ⟨n, d, t, cov, dis, pos, glue⟩ :=
    place _ (measurableSet_lt measurable_const (mass_measurable hE mh)) large
  let V (i : Fin n) := A (t i) (d i) ∩ {x | average ν (Prod.mk x ⁻¹' E) (C (d i)) < a}
  by_contra no
  have frequent (i : Fin n) : ∃ᶠ x in L, x ∈ V i := by
    intro bad
    apply no
    refine ⟨t i, d i, pos i, bad.mono fun x hx hmem => le_of_not_gt ?_⟩
    exact fun low => hx ⟨hmem, low⟩
  obtain ⟨g, fixed, hits⟩ := glue V
    (fun i => (ha _ _).inter (measurableSet_lt (mass_measurable hE (hc _)) measurable_const))
    (fun _ => inter_subset_left) frequent
  obtain ⟨x, ⟨high, low⟩, eq⟩ :=
    (hits.and_eventually (eventually_countable_forall.mpr fun i => inv (g i))).exists
  change a < average ν (Prod.mk x ⁻¹' E) H at high
  rw [← cov] at high ph
  refine high.not_ge (partition_bound (fun i => hc (d i)) (fun i => pc (d i)) dis ?_ ph)
  intro i
  rw [← mass_congr (eq i)]
  have cut : C (d i) ∩ S (g i) ⁻¹' (Prod.mk (T (g i) x) ⁻¹' E) =
      C (d i) ∩ (Prod.mk (T (g i) x) ⁻¹' E) := by
    ext y
    by_cases hy : y ∈ C (d i)
    · simp [hy, fixed i y hy]
    · simp [hy]
  unfold average
  rw [cut]
  exact (low i).2

variable [Countable ι]

omit [MeasurableSpace X] in
include pc in
private theorem threshold (cover : ∀ y, ∃ c, y ∈ C c)
    (positive : ∃ᶠ x in L, ν (Prod.mk x ⁻¹' E) ≠ 0) :
    ∃ c, ∃ a : ℝ, 0 < a ∧ ∃ᶠ x in L, a < average ν (Prod.mk x ⁻¹' E) (C c) := by
  by_contra no
  have tiny (c : ι) (q : ℚ) :
      ∀ᶠ x in L, 0 < (q : ℝ) → average ν (Prod.mk x ⁻¹' E) (C c) ≤ q := by
    by_cases h : 0 < (q : ℝ)
    · have bad : ¬ ∃ᶠ x in L, (q : ℝ) < average ν (Prod.mk x ⁻¹' E) (C c) :=
        fun hx => no ⟨c, q, h, hx⟩
      exact (not_frequently.mp bad).mono fun _ hx _ => le_of_not_gt hx
    exact Eventually.of_forall fun _ hp => (h hp).elim
  obtain ⟨x, pos, hx⟩ := (positive.and_eventually (eventually_countable_forall.mpr
    fun c => eventually_countable_forall.mpr (tiny c))).exists
  have zero (c : ι) : ν (C c ∩ (Prod.mk x ⁻¹' E)) = 0 := by
    have h : average ν (Prod.mk x ⁻¹' E) (C c) ≤ 0 := by
      by_contra! lt
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn lt
      exact hq'.not_ge (hx c q hq)
    apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    exact le_antisymm (by simpa using (div_le_iff₀ (pc c)).mp h) measureReal_nonneg
  apply pos
  refine measure_mono_null (t := ⋃ c, C c ∩ (Prod.mk x ⁻¹' E)) ?_ (measure_iUnion_null zero)
  intro y hy
  obtain ⟨c, h⟩ := cover y
  exact mem_iUnion.mpr ⟨c, h, hy⟩

omit [IsProbabilityMeasure ν] in
include inv hE in
private theorem propagate (ns : ∀ g, Tendsto (T g) L L) (move : Relocation ν C A T S)
    {a : ℝ} {t c} (bound : ∀ᶠ x in L, x ∈ A t c → a ≤ average ν (Prod.mk x ⁻¹' E) (C c)) :
    ∀ᶠ x in L, ∀ d, x ∈ A t d → a ≤ average ν (Prod.mk x ⁻¹' E) (C d) := by
  apply eventually_countable_forall.mpr
  intro d
  obtain ⟨g, carry, norm⟩ := move t c d
  filter_upwards [inv g, (ns g).eventually bound] with x eq hx
  intro hd
  rw [← mass_congr eq, norm _ (hE.preimage measurable_prodMk_left)]
  exact hx (carry x hd)

include hc pc ha hE inv in
/-- Every positive event invariant under the diagonal moves contains
a positive sample, under the indicated geometric assumptions. -/
theorem sample_below
    (ns : ∀ g, Tendsto (T g) L L) (move : Relocation ν C A T S)
    (place : ∀ c, Placement L C A T S (C c))
    (refineLabel : ∀ t c d, C d ⊆ C c → A t c ⊆ A t d)
    (F : Filtration ℕ m) (gen : (⨆ n, F n) = m)
    (D : ℕ → Ω → ι) (cells : ∀ n y, MeasurableSet[F n] (C (D n y)))
    (inside : ∀ n y, y ∈ C (D n y))
    (atom : ∀ n y U, MeasurableSet[F n] U → y ∈ U → C (D n y) ⊆ U)
    (basis : ∀ c, ∀ y ∈ C c, ∀ᶠ n in atTop, C (D n y) ⊆ C c)
    (positive : ∃ᶠ x in L, ν (Prod.mk x ⁻¹' E) ≠ 0) :
    ∃ t, (∃ᶠ x in L, ν (Prod.mk x ⁻¹' sample C A t) ≠ 0) ∧
      ∀ᶠ x in L, ∀ᵐ y ∂ν, (x,y) ∈ sample C A t → (x,y) ∈ E := by
  obtain ⟨k, a, apos, large⟩ := threshold pc (fun y => ⟨D 0 y, inside 0 y⟩) positive
  obtain ⟨t, c, pos, bound⟩ := one_cell hc pc ha hE inv (place k) (hc k) (pc k) large
  refine ⟨t, pos.mono fun x h => ?_, ?_⟩
  · have sub : C c ⊆ Prod.mk x ⁻¹' sample C A t :=
      fun y hy => mem_iUnion.mpr ⟨c, h, hy⟩
    exact fun zero => (pc c).ne' ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr
      (measure_mono_null sub zero))
  filter_upwards [propagate hE inv ns move bound] with x hx
  have density := simultaneous ν F ν (fun _ : Unit => id)
    (fun _ => QuasiMeasurePreserving.id ν) gen (Prod.mk x ⁻¹' E)
    (hE.preimage measurable_prodMk_left) (fun n y => C (D n y)) cells
    (fun n y => pc (D n y)) atom (fun _ => 1) (half_pos apos)
  filter_upwards [density] with y hy
  intro hit
  obtain ⟨j, hj⟩ := mem_iUnion.mp hit
  have freq : ∃ᶠ n in atTop, a / 2 < average ν (Prod.mk x ⁻¹' E) (C (D n y)) :=
    ((basis j y hj.2).mono fun n hn =>
      (half_lt_self apos).trans_le (hx _ (refineLabel t j _ hn hj.1))).frequently
  obtain ⟨_, got⟩ := hy (by simpa using freq)
  exact got

/-- Order in the iterated quotient, with no measure on the first factor. -/
def Below (L : Filter X) (ν : Measure Ω) (U V : Set (X × Ω)) : Prop :=
  ∀ᶠ x in L, ∀ᵐ y ∂ν, (x,y) ∈ U → (x,y) ∈ V

/-- Least upper bound among measurable events. The label set may be
uncountable, and the pointwise union need not be measurable. -/
def Generated (L : Filter X) (ν : Measure Ω) (C : ι → Set Ω) (A : τ → ι → Set X)
    (E : Set (X × Ω)) : Prop :=
  ∀ W, MeasurableSet W →
    (∀ t, Below L ν (sample C A t) E → Below L ν (sample C A t) W) → Below L ν E W

section
variable [Group G] [Countable G] [MulAction G X] [MulAction G Ω]

private def act (g : G) (z : X × Ω) : X × Ω := (g • z.1, g • z.2)

omit [MeasurableSpace X] m [Countable G] in
private theorem orbit_iff (g : G) (W : Set (X × Ω)) (x : X) (y : Ω) :
    (g • x, g • y) ∈ ⋂ h : G, act h ⁻¹' W ↔ (x,y) ∈ ⋂ h : G, act h ⁻¹' W := by
  simp only [mem_iInter, mem_preimage, act, smul_smul]
  exact ⟨fun h k => by simpa using h (k * g⁻¹), fun h k => h (k * g)⟩

variable (mx : ∀ g : G, Measurable (fun x : X => g • x))
  (my : ∀ g : G, Measurable (fun y : Ω => g • y))
  (nx : ∀ g : G, Tendsto (fun x : X => g • x) L L)
  (ny : ∀ g : G, Tendsto (fun y : Ω => g • y) (ae ν) (ae ν))
  (stable : ∀ (g : G) t x y, (x,y) ∈ sample C A t → (g • x,g • y) ∈ sample C A t)

omit [Countable G] [Countable ι] [CountableInterFilter L] [IsProbabilityMeasure ν]
    [MeasurableSpace X] in
include nx ny stable in
private theorem move_below {t : τ} {W : Set (X × Ω)} (h : Below L ν (sample C A t) W)
    (g : G) : Below L ν (sample C A t) (act g ⁻¹' W) := by
  filter_upwards [(nx g).eventually h] with x hx
  filter_upwards [(ny g).eventually hx] with y hy
  exact fun hxy => hy (stable g t x y hxy)

omit [IsProbabilityMeasure ν] [Countable ι] in
include mx my nx ny stable hE in
/-- Passing from positive samples to the entire fixed algebra needs
only a countable intersection over the group. No completeness of a
pointwise union of labels is assumed. -/
theorem fixed_iff_generated
    (extract : ∀ U : Set (X × Ω), MeasurableSet U →
      (∀ g : G, ∀ᶠ x in L, ∀ᵐ y ∂ν, (g • x,g • y) ∈ U ↔ (x,y) ∈ U) →
      (∃ᶠ x in L, ν (Prod.mk x ⁻¹' U) ≠ 0) →
      ∃ t, (∃ᶠ x in L, ν (Prod.mk x ⁻¹' sample C A t) ≠ 0) ∧ Below L ν (sample C A t) U) :
    (∀ g : G, ∀ᶠ x in L, ∀ᵐ y ∂ν, (g • x,g • y) ∈ E ↔ (x,y) ∈ E) ↔
    Generated L ν C A E := by
  have ma (g : G) : Measurable (act g : X × Ω → X × Ω) :=
    (mx g).prodMap (my g)
  constructor
  · intro hinv W hw least
    let B := ⋂ g : G, act g ⁻¹' W
    have mb : MeasurableSet B := MeasurableSet.iInter fun g => hw.preimage (ma g)
    have bw : B ⊆ W := by
      intro z hz
      simpa [act] using (mem_iInter.mp hz (1 : G))
    have hdiff (g : G) : ∀ᶠ x in L, ∀ᵐ y ∂ν,
        (g • x,g • y) ∈ E \ B ↔ (x,y) ∈ E \ B := by
      filter_upwards [hinv g] with x hx
      filter_upwards [hx] with y hy
      exact and_congr hy (not_congr (orbit_iff g W x y))
    have zero : ¬ ∃ᶠ x in L, ν (Prod.mk x ⁻¹' (E \ B)) ≠ 0 := by
      intro pos
      obtain ⟨t, nonzero, under⟩ := extract _ (hE.diff mb) hdiff pos
      have tw := least t (under.mono fun _ h => h.mono fun _ hy hmem => (hy hmem).1)
      have allg := eventually_countable_forall.mpr (fun g : G => move_below nx ny stable tw g)
      obtain ⟨x, hit, hx, hg⟩ := (nonzero.and_eventually (under.and allg)).exists
      have never : ∀ᵐ y ∂ν, (x,y) ∉ sample C A t := by
        filter_upwards [hx, ae_all_iff.mpr hg] with y hy hy'
        exact fun h => (hy h).2 (mem_iInter.mpr fun g => hy' g h)
      exact hit (compl_mem_ae_iff.mp never)
    filter_upwards [not_frequently.mp zero] with x hx
    have off : ∀ᵐ y ∂ν, (x,y) ∉ E \ B := compl_mem_ae_iff.mpr (not_not.mp hx)
    filter_upwards [off] with y hy
    exact fun h => bw (Classical.byContradiction fun hn => hy ⟨h, hn⟩)
  intro gen g
  have moved (k : G) : Below L ν E (act k ⁻¹' E) :=
    gen _ (hE.preimage (ma k)) fun _ h => move_below nx ny stable h k
  filter_upwards [moved g, (nx g).eventually (moved g⁻¹)] with x hx hi
  filter_upwards [hx, (ny g).eventually hi] with y hy hj
  exact ⟨fun h => by simpa [act] using hj h, hy⟩


include hc pc ha hE mx my nx ny in
/-- Fixed-algebra identification for a single moving input. All geometric
hypotheses concern the presentation, independently of the tested event.
Subdivision is allowed before moving a labelled piece. -/
theorem single_input
    (move : Relocation ν C A (fun (g : G) x => g • x) (fun g y => g • y))
    (place : ∀ c, Placement L C A (fun (g : G) x => g • x) (fun g y => g • y) (C c))
    (refineLabel : ∀ t c d, C d ⊆ C c → A t c ⊆ A t d)
    (pieces : ∀ (g : G) c, ∀ y ∈ C c, ∃ b d, y ∈ C b ∧ C b ⊆ C c ∧
      g • y ∈ C d ∧ ∀ t x, x ∈ A t b → g • x ∈ A t d)
    (F : Filtration ℕ m) (gen : (⨆ n, F n) = m)
    (D : ℕ → Ω → ι) (cells : ∀ n y, MeasurableSet[F n] (C (D n y)))
    (inside : ∀ n y, y ∈ C (D n y))
    (atom : ∀ n y U, MeasurableSet[F n] U → y ∈ U → C (D n y) ⊆ U)
    (basis : ∀ c, ∀ y ∈ C c, ∀ᶠ n in atTop, C (D n y) ⊆ C c) :
    (∀ g : G, ∀ᶠ x in L, ∀ᵐ y ∂ν, (g • x,g • y) ∈ E ↔ (x,y) ∈ E) ↔
    Generated L ν C A E := by
  have preserve (g : G) t x y (h : (x,y) ∈ sample C A t) :
      (g • x,g • y) ∈ sample C A t := by
    obtain ⟨c, hit⟩ := mem_iUnion.mp h
    obtain ⟨b, d, _, sub, hd, hp⟩ := pieces g c y hit.2
    exact mem_iUnion.mpr ⟨d, hp t x (refineLabel t c b sub hit.1), hd⟩
  apply fixed_iff_generated hE mx my nx ny preserve
  intro U hU hu positive
  exact sample_below hc pc ha hU
    (fun g => (hu g).mono fun _ h => Filter.eventuallyEqSet_iff.mpr h)
    nx move place refineLabel F gen D cells inside atom basis positive

end

end InfinitaryCombinatorics.Formalizations.UniversalNull.DiagonalDensity
