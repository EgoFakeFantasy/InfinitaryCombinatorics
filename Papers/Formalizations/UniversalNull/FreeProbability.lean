import Formalizations.UniversalNull.MountedReadings

/-! A strictly positive charge on an independent factor induces a
strict name over the other column. The quotient is constructed by
pushing the constant probability across the two-element base. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open Relative

open Classical in
def twoPoint (Y : Type*) [BooleanAlgebra Y] : BoundedLatticeHom Prop Y where
  toFun p := if p then ⊤ else ⊥
  map_top' := ite_eq_left trivial
  map_bot' := ite_eq_right id
  map_inf' p q := by
    rw [show p ⊓ q = (p ∧ q) from rfl]
    by_cases a : p <;> by_cases b : q <;> simp [a,b]
  map_sup' p q := by
    rw [show p ⊔ q = (p ∨ q) from rfl]
    by_cases a : p <;> by_cases b : q <;> simp [a,b]

theorem twoPoint_gc (Y : Type*) [BooleanAlgebra Y] :
    GaloisConnection (fun y : Y => y ≠ ⊥) (twoPoint Y) := by
  intro y p
  change (y ≠ ⊥ → p) ↔ y ≤ _
  by_cases h : p <;> simp [twoPoint,h]

variable {Y T A M : Type u} [CompleteBooleanAlgebra Y] [CompleteBooleanAlgebra T]
    [CompleteBooleanAlgebra A] [CompleteBooleanAlgebra M]
    {l : CompleteLatticeHom Y A} {r : CompleteLatticeHom T A}

variable (h : FreeColumns l r)

include h in
theorem FreeColumns.project_right (t : T) : project l (r t) = twoPoint Y (t ≠ ⊥) := by
  by_cases nt : t = ⊥
  · subst t
    rw [BotHomClass.map_bot]
    have z : project l ⊥ = ⊥ := bot_unique ((project_le l).mpr bot_le)
    simp [z,twoPoint]
  have u : (project l (r t))ᶜ = ⊥ :=
    ((h.zero _ _).mp ((project_inf_eq_bot l).mp (by simp))).resolve_right nt
  exact (compl_injective (by rwa [compl_top])).trans (by simp [twoPoint,nt])

open Classical in
include h in
theorem FreeColumns.quotient {p : T → ℝ≥0∞} (hp : Charge p)
    (pos : ∀ t, t ≠ ⊥ → 0 < p t) :
    ∃ q, StrictName (project l) q ∧
      (∀ t, ∀ᶠ x in residual (Point Y), q x (r t) = p t) ∧
      ∀ t y, ∀ᶠ x in residual (Point Y),
        q x (r t ⊓ l y) = if x y then p t else 0 := by
  have strict : StrictName (fun t : T => twoPoint Y (t ≠ ⊥))
      (fun _ : Point Y => p) := by
    refine ⟨fun _ => hp,fun t => ⟨_,measurable_const,EventuallyEq.rfl⟩,?_⟩
    intro t
    apply Eventually.of_forall
    intro x
    by_cases n : t = ⊥
    · subst t
      simp [twoPoint,hp.1]
    simp [twoPoint,n,pos t n]
  exact strict_push (twoPoint T) (twoPoint Y) r.toBoundedLatticeHom l.toBoundedLatticeHom
    _ _ (project l) (twoPoint_gc T) (twoPoint_gc Y) (proj_gc l) h.project_right
    (swap_free h).dense _ strict

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
