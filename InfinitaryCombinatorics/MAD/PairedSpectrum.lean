import InfinitaryCombinatorics.Filters.RowPowerPIdeal
import InfinitaryCombinatorics.MAD.RowPowerDiagonal
import InfinitaryCombinatorics.MAD.RowPowerPositive
import InfinitaryCombinatorics.MAD.SummableAntichain

/-!
# Two representatives of each degree in a copy of the powerset modulo finite

Use the same summable ideals as in the original embedding. Within
each degree there is a strict Rudin–Keisler step from the summable
representative to its row power. These comparisons persist throughout
the embedding, with no reverse Rudin–Keisler map even across indices.
-/
namespace InfinitaryCombinatorics.SetIdeal
open Set Cardinal
open scoped NNReal

variable (e : ℕ ≃ ℕ × ℕ)

/-- Both presentations are tall P-ideals. The row power fails P⁺. -/
theorem summable_rowPower_pair {J : SetIdeal ℕ} (hp : J.IsProper) (ht : Tall J)
    {w : ℕ → ℝ≥0} (eq : J = summableIdeal w) :
    (Admissible J ∧ Tall J ∧ PIdeal J ∧ FSigma J) ∧
    (Admissible (rowPower e J) ∧ Tall (rowPower e J) ∧ PIdeal (rowPower e J) ∧
      ¬ PositivePseudointersections (rowPower e J)) ∧
    (RudinBlass J (rowPower e J) ∧ KatetovBlass (rowPower e J) J ∧
      ¬ RudinKeisler (rowPower e J) J) := by
  subst J
  have a := summable_admissible w ((summable_proper w).mp hp)
  exact ⟨⟨a,ht,summable_pIdeal w,summable_fsigma w⟩,
    ⟨rowPower_admissible e a,(rowPower_tall_iff e a).mpr ht,
      rowPower_pIdeal e (summable_pIdeal w),rowPower_not_pPlus e a⟩,
    rowPower_rb e a,rowPower_kb e _,rowPower_not_rk e a (summable_fsigma w)⟩

/-- One copy of the quotient, with two representatives per degree.
The second representative gives another embedding under inclusion,
Katětov–Blass and Katětov. -/
theorem paired_pIdeal_spectrum :
    ∃ q : RelEmbedding (α := ModFin) (β := SetIdeal ℕ) (· ≤ ·) Katetov,
      (∀ x, Admissible (q x) ∧ Tall (q x) ∧ PIdeal (q x) ∧ FSigma (q x) ∧
        ∃ w : ℕ → ℝ≥0, q x = summableIdeal w) ∧
      (∀ x, Admissible (rowPower e (q x)) ∧ Tall (rowPower e (q x)) ∧
        PIdeal (rowPower e (q x)) ∧ ¬ PositivePseudointersections (rowPower e (q x))) ∧
      ∀ x y, (PcfProject.Ideal.Le (rowPower e (q x)) (rowPower e (q y)) ↔ x ≤ y) ∧
        (KatetovBlass (rowPower e (q x)) (rowPower e (q y)) ↔ x ≤ y) ∧
        (Katetov (rowPower e (q x)) (rowPower e (q y)) ↔ x ≤ y) ∧
        ¬ RudinKeisler (rowPower e (q x)) (q y) := by
  obtain ⟨q,spec,rels⟩ := summable_quotient_embedding
  choose w _ _ _ eq using fun x => (spec x).2.2
  have pair (x) := summable_rowPower_pair e (spec x).1 (spec x).2.1 (eq x)
  have a (x) := (pair x).1.1
  refine ⟨q,fun x => ⟨a x,(pair x).1.2.1,(pair x).1.2.2.1,
    (pair x).1.2.2.2,w x,eq x⟩,fun x => (pair x).2.1,fun x y => ?_⟩
  exact ⟨(rowPower_le_iff e _ _).trans (rels x y).1,
    (rowPower_katetovBlass_iff e e (a x) (a y)).trans (rels x y).2,
    (rowPower_katetov_iff e e (a x) (a y)).trans q.map_rel_iff,
    rowPower_not_rk e (a x) (pair y).1.2.2.2⟩

/-- Continuum many pairwise Katětov-incomparable Borel tall P-ideals
with hereditary Cantor FinBW and without P⁺. Each shares a Katětov–Blass degree with a tall summable
ideal strictly below it in the Rudin–Keisler order. -/
theorem rowPower_antichain_continuum :
    ∃ G : Set (SetIdeal ℕ), #G = 𝔠 ∧ IsAntichain Katetov G ∧
      ∀ J ∈ G, Admissible J ∧ Tall J ∧ PIdeal J ∧ MeasurableSet (codes J) ∧
        HereditaryCantorFinBW J ∧ ¬ PositivePseudointersections J ∧
        ∃ w : ℕ → ℝ≥0, Tall (summableIdeal w) ∧ J = rowPower e (summableIdeal w) ∧
          RudinBlass (summableIdeal w) J ∧ KatetovBlass J (summableIdeal w) ∧
          ¬ RudinKeisler J (summableIdeal w) := by
  obtain ⟨F,hF,anti,spec⟩ := MADTheory.summable_antichain_continuum
  let f (I : F) := rowPower e I.val
  have inj : Function.Injective f := fun _ _ he => Subtype.ext (rowPower_injective e he)
  have ad (I : F) : Admissible I.val := by
    obtain ⟨hp,ht,_,_,_,_,eq⟩ := spec _ I.property
    exact (summable_rowPower_pair e hp ht eq).1.1
  refine ⟨range f,(mk_range_eq f inj).trans hF,?_,?_⟩
  · rintro _ ⟨I,rfl⟩ _ ⟨K,rfl⟩ ne h
    exact anti I.property K.property (fun he => ne (congrArg (rowPower e) he))
      ((rowPower_katetov_iff e e (ad I) (ad K)).mp h)
  rintro _ ⟨I,rfl⟩
  obtain ⟨hp,ht,w,_,_,_,eq⟩ := spec _ I.property
  obtain ⟨⟨ai,_,_,hf⟩,⟨a,t,p,no⟩,rb,kb,rk⟩ := summable_rowPower_pair e hp ht eq
  have bor : MeasurableSet (codes I.val) := by
    rw [eq]
    exact (weight_submeasure w).fin_borel (weight_lsc w)
  have conv := (rowPower_hereditaryCantorFinBW_iff e).mpr (hf.hereditaryCantorFinBW ai)
  refine ⟨a,t,p,rowPower_borel e bor,conv,no,w,?_⟩
  rw [← eq]
  exact ⟨ht,rfl,rb,kb,rk⟩

end InfinitaryCombinatorics.SetIdeal
