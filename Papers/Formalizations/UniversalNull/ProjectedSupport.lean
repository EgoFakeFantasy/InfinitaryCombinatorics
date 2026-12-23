import Formalizations.UniversalNull.AlignedProduct
import Formalizations.UniversalNull.StrictFiberCharge

/-! From positive support on dense conditions to every projected Boolean value. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal

variable {X A : Type*} [TopologicalSpace X] [BaireSpace X] [MeasurableSpace X] [BorelSpace X]
    [BooleanAlgebra A]

def PosRead (p : X → ℝ≥0∞) (b : events (residual X)) : Prop :=
  ∃ s : Set X, ∃ hs : MeasurableSet s, event _ s hs = b ∧
    ∀ᶠ x in residual X, 0 < p x ↔ x ∈ s

theorem Readable.positive {p : X → ℝ≥0∞} (h : Readable p) :
    ∃ b, PosRead p b := by
  obtain ⟨g,m,e⟩ := h
  have ms : MeasurableSet {x | 0 < g x} := measurableSet_lt measurable_const m
  exact ⟨_,_,ms,rfl,e.mono fun x hx => by rw [hx]; rfl⟩

theorem PosRead.mono {p q : X → ℝ≥0∞} {b c : events (residual X)}
    (hp : PosRead p b) (hq : PosRead q c) (le : ∀ x, p x ≤ q x) : b ≤ c := by
  obtain ⟨s,ms,rfl,es⟩ := hp
  obtain ⟨t,mt,rfl,et⟩ := hq
  apply (event_le _).mpr
  filter_upwards [es,et] with x hs ht
  exact fun h => ht.mp ((hs.mpr h).trans_le (le x))

theorem dense_below {a b : A} (D : Set A)
    (dense : ∀ x, x ≠ ⊥ → ∃ d ∈ D, d ≠ ⊥ ∧ d ≤ x)
    (bound : ∀ d ∈ D, d ≤ a → d ≤ b) : a ≤ b := by
  by_contra no
  have nz : a ⊓ bᶜ ≠ ⊥ := by
    intro h
    apply no
    calc
      a = a ⊓ b ⊔ a ⊓ bᶜ := sup_inf_inf_compl.symm
      _ ≤ b := by rw [h,sup_bot_eq]; exact inf_le_right
  obtain ⟨d,hd,ne,le⟩ := dense _ nz
  exact ne (bot_unique ((le_inf (bound _ hd (le.trans inf_le_left))
    (le.trans inf_le_right)).trans inf_compl_eq_bot.le))

variable (k : events (residual X) → A) (π : A → events (residual X))
    (adj : GaloisConnection π k) (q : X → A → ℝ≥0∞) (hq : ∀ x, Charge (q x))
    (read : ∀ a, Readable (fun x => q x a))
    (base : ∀ b, PosRead (fun x => q x (k b)) b)
    (D : Set A) (dense : ∀ x, x ≠ ⊥ → ∃ d ∈ D, d ≠ ⊥ ∧ d ≤ x)
    (hit : ∀ d ∈ D, PosRead (fun x => q x d) (π d))

include adj hq read base dense hit in
theorem projected_support (a : A) : PosRead (fun x => q x a) (π a) := by
  obtain ⟨b,hb⟩ := (read a).positive
  have up := hb.mono (base (π a)) (fun x => (hq x).mono (adj.le_u_l a))
  have low : π a ≤ b := (adj a b).mpr (dense_below D dense fun d hd le =>
    (adj d b).mp ((hit d hd).mono hb (fun x => (hq x).mono le)))
  rwa [le_antisymm low up]

include adj hq read base dense hit in
theorem projected_strict :
    ∃ keep : X → A → Prop,
      (∀ a, ∃ s : Set X, ∃ hs : MeasurableSet s, event _ s hs = π a ∧
        ∀ᶠ x in residual X, keep x a ↔ x ∈ s) ∧
      ∀ x, ∃ p : Completion (Survives (keep x)) → ℝ≥0∞, Charge p ∧
        (∀ a, p (classValue (keep x) a) = q x a) ∧ ∀ b, b ≠ ⊥ → 0 < p b := by
  exact ⟨fun x a => 0 < q x a,projected_support k π adj q hq read base D dense hit,
    fun x => strict_quotient (hq x) _ (fun _ => Iff.rfl)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
