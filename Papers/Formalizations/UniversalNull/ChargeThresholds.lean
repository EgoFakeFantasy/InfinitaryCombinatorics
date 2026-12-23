import Formalizations.UniversalNull.AlgebraColours

/-! Only the residual equivalence classes of the values of a charge are
needed. Countably many Boolean comparisons encode one such class. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative
open scoped InfinitaryCombinatorics.Forcing

open Cardinal

open MeasurableSpace Synchronous
variable {Q Q' R W : Type u}
    [CompleteBooleanAlgebra Q] [CompleteBooleanAlgebra Q']
    [CompleteBooleanAlgebra R] [CompleteBooleanAlgebra W]

def thresholdValue (f : Point R → ℝ≥0∞) (a : ℚ) : R :=
  sSup {b | ∀ᶠ x in residual (Point R), x b → (f x).toReal < (a : ℝ)}

theorem threshold_read {f : Point R → ℝ≥0∞} (r : Readable f) (a : ℚ) :
    ∀ᶠ x in residual (Point R), x (thresholdValue f a) ↔ (f x).toReal < (a : ℝ) := by
  obtain ⟨g,m,e⟩ := r
  obtain ⟨b,d⟩ := trace_rep {x | (g x).toReal < (a : ℝ)}
    (measurableSet_lt m.ennreal_toReal measurable_const)
  have k : ∀ᶠ x in residual (Point R), x b ↔ (f x).toReal < (a : ℝ) := by
    filter_upwards [d,e] with x h t
    rw [t]
    exact h
  have l : thresholdValue f a = b := by
    apply le_antisymm _ (le_sSup (show b ∈ {c | ∀ᶠ x in residual (Point R),
      x c → (f x).toReal < (a : ℝ)} from k.mono fun _ h => h.mp))
    apply sSup_le
    intro c u
    apply (trace_residual_le _ _).mp
    filter_upwards [u,k] with x h t
    exact fun p => t.mpr (h p)
  rwa [l]

abbrev ChargeTests := ℚ → Set (Label.{u} × Label.{u})

def Ink.tests (u : Ink Q) (v : Ink R) (p : Point R → Q → ℝ≥0∞) : ChargeTests.{u} :=
  fun t => Ink.graph u v (fun z => thresholdValue (fun x => p x z) t)

theorem charge_finite {p : Q → ℝ≥0∞} (h : Charge p) (a : Q) : p a ≠ ⊤ :=
  ((h.mono (le_top : a ≤ ⊤)).trans_eq h.2.1).trans_lt ENNReal.one_lt_top |>.ne

theorem Ink.coherent_tests {u : Ink Q} {v : Ink R} {u' : Ink Q'} {v' : Ink W}
    {i : CompleteLatticeHom Q Q'} {j : CompleteLatticeHom R W}
    (a : Ink.Agrees u u' i) (b : Ink.Agrees v v' j)
    {p : Point R → Q → ℝ≥0∞} {q : Point W → Q' → ℝ≥0∞}
    (e : Ink.tests u v p = Ink.tests u' v' q)
    {r t} (hp : StrictName r p) (hq : StrictName t q) : Coherent i j p q := by
  intro z
  have h (l : ℚ) : ∀ᶠ y in residual (Point W),
      (q y (i z)).toReal < (l : ℝ) ↔
        (p (stonePull j.toBoundedLatticeHom y) z).toReal < (l : ℝ) := by
    have d := Ink.square a b (f := fun x => thresholdValue (fun w => p w x) l)
      (g := fun x => thresholdValue (fun w => q w x) l) (congrFun e l) z
    filter_upwards [threshold_read (hq.read (i z)) l,
      (residual_pull j.toBoundedLatticeHom _ (Relative.proj_gc j)).eventually
        (threshold_read (hp.read z) l)] with y m n
    rw [← m,← n,← d]
    rfl
  filter_upwards [eventually_countable_forall.mpr h] with y d
  apply (ENNReal.toReal_eq_toReal_iff' (charge_finite (hq.charge y) _)
    (charge_finite (hp.charge _) _)).mp
  rcases lt_trichotomy (q y (i z)).toReal
      (p (stonePull j.toBoundedLatticeHom y) z).toReal with l|l|l
  · obtain ⟨a,x,t⟩ := exists_rat_btwn l
    exact (t.not_gt ((d a).mp x)).elim
  · exact l
  obtain ⟨a,x,t⟩ := exists_rat_btwn l
  exact (t.not_gt ((d a).mpr x)).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
