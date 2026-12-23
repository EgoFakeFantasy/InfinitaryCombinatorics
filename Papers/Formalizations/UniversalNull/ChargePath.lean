import Formalizations.UniversalNull.ReadableCharge
import Formalizations.UniversalNull.RectangleSqueeze

/-! Arbitrary joint events under a fixed test cut of a readable charge. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Filter Set DiagonalDensity SamplerState
open scoped ENNReal

variable {X Ω A : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    (ν : Measure Ω) [IsFiniteMeasure ν] [CompleteBooleanAlgebra A]
    (H : Set Ω) (mh : MeasurableSet H)
    (j : BoundedLatticeHom A (events ((residual X).curry (ae ν))))
    (pres : ∀ s, IsLUB (j '' s) (j (sSup s)))
    (D : Set A) (zero : ⊥ ∈ D) (one : ⊤ ∈ D)
    (inter : ∀ u ∈ D, ∀ v ∈ D, u ⊓ v ∈ D)
    (dense : ∀ x, x ≠ ⊥ → ∃ d ∈ D, d ≠ ⊥ ∧ d ≤ x)

include mh pres zero one inter dense in
theorem scaled_charge_path (q : X → A → ℝ≥0∞) (hq : ∀ x, Charge (q x))
    (read : ∀ a, Readable (fun x => q x a)) (t : A) (c₀ : ℝ) (hc₀ : 0 ≤ c₀)
    (total : ∀ᶠ x in residual X, c₀ * (q x t).toReal = (ν.restrict H).real univ)
    (rect : ∀ d ∈ D, ∃ E, ∃ me : MeasurableSet E, event _ E me = j d ∧
      ∀ᶠ x in residual X, (ν.restrict H).real (fibre E x) = c₀ * (q x (d ⊓ t)).toReal)
    (a : A) (V : Set (X × Ω)) (mv : MeasurableSet V) (ev : event _ V mv = j a) :
    ∀ᶠ x in residual X, (ν.restrict H).real (fibre V x) = c₀ * (q x (a ⊓ t)).toReal := by
  choose g mg eg using read
  let p := fun b x => c₀ * (g (b ⊓ t) x).toReal
  have eq (b) : ∀ᶠ x in residual X, p b x = c₀ * (q x (b ⊓ t)).toReal :=
    (eg (b ⊓ t)).mono fun _ h => congrArg (fun r : ℝ≥0∞ => c₀ * r.toReal) h.symm
  have inc (b c : A) (le : b ≤ c) : ∀ᶠ x in residual X, p b x ≤ p c x := by
    filter_upwards [eq b,eq c] with x hb hc
    rw [hb,hc]
    apply mul_le_mul_of_nonneg_left _ hc₀
    apply ENNReal.toReal_mono _ ((hq x).mono (inf_le_inf le le_rfl))
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (((hq x).mono le_top).trans_eq (hq x).2.1)
  have comp (b : A) : ∀ᶠ x in residual X, p bᶜ x = (ν.restrict H).real univ - p b x := by
    filter_upwards [eq b,eq bᶜ,total] with x hb hc ht
    rw [hc,hb,← ht,eq_sub_iff_add_eq]
    have h := (hq x).valuation (bᶜ ⊓ t) (b ⊓ t)
    rw [← inf_sup_right,sup_comm bᶜ b,sup_compl_eq_top,top_inf_eq,inf_inf_inf_comm,inf_comm bᶜ b,inf_compl_eq_bot,
      bot_inf_eq,(hq x).1,ENNReal.toReal_zero,add_zero] at h
    rw [← mul_add,h]
  have val (b c : A) : ∀ᶠ x in residual X, p (b ⊔ c) x + p (b ⊓ c) x = p b x + p c x := by
    filter_upwards [eq (b ⊔ c),eq (b ⊓ c),eq b,eq c] with x h k l m
    rw [h,k,l,m,inf_sup_right]
    have e := (hq x).valuation (b ⊓ t) (c ⊓ t)
    rw [inf_inf_inf_comm,inf_idem] at e
    rw [← mul_add,← mul_add,e]
  have base (d) (hd : d ∈ D) : ∃ E, ∃ me : MeasurableSet E, event _ E me = j d ∧
      ∀ᶠ x in residual X, (ν.restrict H).real (fibre E x) = p d x := by
    obtain ⟨E,m,e,h⟩ := rect d hd
    exact ⟨E,m,e,(h.and (eq d)).mono fun _ z => z.1.trans z.2.symm⟩
  have z := squeeze_rectangles ν H mh j pres D zero one inter dense p
    (fun b => measurable_const.mul (mg _).ennreal_toReal) inc comp val base a V mv ev
  exact (z.and (eq a)).mono fun _ h => h.1.trans h.2

include mh pres zero one inter dense in
theorem charge_path (q : X → A → ℝ≥0∞) (hq : ∀ x, Charge (q x))
    (read : ∀ a, Readable (fun x => q x a)) (t : A)
    (total : ∀ᶠ x in residual X, (q x t).toReal = (ν.restrict H).real univ)
    (rect : ∀ d ∈ D, ∃ E, ∃ me : MeasurableSet E, event _ E me = j d ∧
      ∀ᶠ x in residual X, (ν.restrict H).real (fibre E x) = (q x (d ⊓ t)).toReal)
    (a : A) (V : Set (X × Ω)) (mv : MeasurableSet V) (ev : event _ V mv = j a) :
    ∀ᶠ x in residual X, (ν.restrict H).real (fibre V x) = (q x (a ⊓ t)).toReal := by
  simpa only [one_mul] using scaled_charge_path ν H mh j pres D zero one inter dense q hq read
    t 1 zero_le_one (by simpa using total) (by simpa using rect) a V mv ev

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
