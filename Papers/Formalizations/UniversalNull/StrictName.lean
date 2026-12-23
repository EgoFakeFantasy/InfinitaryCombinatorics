import Formalizations.UniversalNull.StonePull

/-! A name for a state is represented by a family of charges with Borel
readings per old event. Its positive Boolean values determine the quotient. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal

variable {M W A B : Type*} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra W]
    [BooleanAlgebra A] [BooleanAlgebra B]

structure StrictName (r : A → M) (p : Point M → A → ℝ≥0∞) : Prop where
  charge : ∀ x, Charge (p x)
  read : ∀ a, Readable (fun x => p x a)
  support : ∀ a, ∀ᶠ x in residual (Point M), 0 < p x a ↔ x (r a)

theorem StrictName.completion {r : A → M} {p : Point M → A → ℝ≥0∞} (h : StrictName r p) :
    ∃ keep : Point M → A → Prop,
      (∀ a, ∀ᶠ x in residual (Point M), keep x a ↔ x (r a)) ∧
      ∀ x, ∃ q : Completion (Survives (keep x)) → ℝ≥0∞, Charge q ∧
        (∀ a, q (classValue (keep x) a) = p x a) ∧ ∀ b, b ≠ ⊥ → 0 < q b :=
  ⟨fun x a => 0 < p x a,h.support,fun x => strict_quotient (h.charge x) _ (fun _ => Iff.rfl)⟩

theorem StrictName.truth {r : A → M} {p : Point M → A → ℝ≥0∞} (h : StrictName r p)
    (f : BoundedLatticeHom M A) (adj : GaloisConnection r f) (u : M) :
    ∀ᶠ x in residual (Point M), x u → p x (f u) = 1 := by
  filter_upwards [h.support (f uᶜ)] with x hx
  intro hu
  have off : p x (f uᶜ) = 0 := by
    by_contra ne
    have bad : x uᶜ := (trace_le _ _).mpr (adj.l_u_le uᶜ) (hx.mp (pos_iff_ne_zero.mpr ne))
    rw [map_compl'] at bad
    exact bad hu
  rw [map_compl'] at off
  have add := (h.charge x).2.2 (f u) (f u)ᶜ inf_compl_eq_bot
  rw [sup_compl_eq_top,(h.charge x).2.1,off,add_zero] at add
  exact add.symm

theorem strict_of_dense (k : W → B) (P : B → W) (adj : GaloisConnection P k)
    (q : Point W → B → ℝ≥0∞) (hq : ∀ x, Charge (q x))
    (read : ∀ b, Readable (fun x => q x b))
    (base : ∀ t, ∀ᶠ x in residual (Point W), 0 < q x (k t) ↔ x t)
    (D : Set B) (dense : ∀ x, x ≠ ⊥ → ∃ d ∈ D, d ≠ ⊥ ∧ d ≤ x)
    (hit : ∀ d ∈ D, ∀ᶠ x in residual (Point W), 0 < q x d ↔ x (P d)) :
    StrictName P q := by
  let e := stoneTruth W
  have gc : GaloisConnection (fun b => e (P b)) (fun u => k (e.symm u)) :=
    fun b u => e.le_symm_apply.symm.trans (adj b (e.symm u))
  have truth (u) : PosRead (fun x => q x (k (e.symm u))) u := by
    have h := pos_stone.mpr (base (e.symm u))
    change PosRead _ (e (e.symm u)) at h
    rwa [e.apply_symm_apply] at h
  exact ⟨hq,read,fun b => pos_stone.mp (projected_support _ _ gc q hq read truth
    D dense (fun d hd => pos_stone.mpr (hit d hd)) b)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
