import Formalizations.UniversalNull.StrictName

/-! Preservation of every old strict state name in a correct square whose
rectangles are dense. No choice of a generic point for all old events. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
open MeasureTheory Set Filter SamplerState
open scoped ENNReal

variable {M W A B : Type*} [CompleteBooleanAlgebra M] [CompleteBooleanAlgebra W]
    [BooleanAlgebra A] [BooleanAlgebra B]

theorem proj_zero (f : BoundedLatticeHom M A) (r : A → M) (adj : GaloisConnection r f)
    (a : A) (t : M) : a ⊓ f t = ⊥ ↔ r a ⊓ t = ⊥ := by
  rw [← disjoint_iff,← disjoint_iff,← le_compl_iff_disjoint_right,
    ← le_compl_iff_disjoint_right,← map_compl',adj]

theorem proj_cut (f : BoundedLatticeHom M A) (r : A → M) (adj : GaloisConnection r f)
    (a : A) (t : M) : r (a ⊓ f t) = r a ⊓ t := by
  have test (u : M) : r (a ⊓ f t) ≤ u ↔ r a ⊓ t ≤ u := by
    rw [← disjoint_compl_right_iff,← disjoint_compl_right_iff,disjoint_iff,disjoint_iff,
      ← proj_zero f r adj,inf_assoc,← InfHomClass.map_inf,proj_zero f r adj,inf_assoc]
  exact le_antisymm ((test _).mpr le_rfl) ((test _).mp le_rfl)

open Classical in
theorem strict_push (f : BoundedLatticeHom M A) (g : BoundedLatticeHom M W)
    (i : BoundedLatticeHom A B) (k : BoundedLatticeHom W B)
    (r : A → M) (s : W → M) (P : B → W)
    (ar : GaloisConnection r f) (as' : GaloisConnection s g) (ap : GaloisConnection P k)
    (correct : ∀ a, P (i a) = g (r a))
    (dense : ∀ b : B, b ≠ ⊥ → ∃ a t, i a ⊓ k t ≠ ⊥ ∧ i a ⊓ k t ≤ b)
    (p : Point W → A → ℝ≥0∞) (hp : StrictName (fun a => g (r a)) p) :
    ∃ q : Point W → B → ℝ≥0∞, StrictName P q ∧
      (∀ a, ∀ᶠ x in residual (Point W), q x (i a) = p x a) ∧
      ∀ a t, ∀ᶠ x in residual (Point W),
        q x (i a ⊓ k t) = if x t then p x a else 0 := by
  have kill (a t) (h : i a ⊓ k t = ⊥) : a ⊓ f (s t) = ⊥ := by
    rw [proj_zero k P ap,correct,inf_comm,proj_zero g s as',inf_comm] at h
    rwa [proj_zero f r ar]
  have tr (u : M) : ∀ᶠ x in residual (Point W), x (g u) → p x (f u) = 1 := by
    filter_upwards [hp.support (f uᶜ)] with x hx
    intro hu
    have off : p x (f uᶜ) = 0 := by
      by_contra ne
      have le : g (r (f uᶜ)) ≤ g uᶜ := inf_eq_left.mp (by
        rw [← InfHomClass.map_inf,inf_eq_left.mpr (ar.l_u_le uᶜ)])
      have bad : x (g uᶜ) := (trace_le _ _).mpr le (hx.mp (pos_iff_ne_zero.mpr ne))
      rw [map_compl',map_compl'] at bad
      exact bad hu
    rw [map_compl'] at off
    have add := (hp.charge x).2.2 (f u) (f u)ᶜ inf_compl_eq_bot
    rw [sup_compl_eq_top,(hp.charge x).2.1,off,add_zero] at add
    exact add.symm
  obtain ⟨q,hq,rq,old,cut⟩ := aligned_product p hp.charge hp.read i k id
    (fun t => ⟨_,(trace_open t).measurableSet,Eventually.of_forall fun _ => Iff.rfl⟩)
    f g s as' kill tr
  refine ⟨q,?_,old,cut⟩
  have base (t : W) : ∀ᶠ x in residual (Point W), 0 < q x (k t) ↔ x t := by
    filter_upwards [cut ⊤ t] with x hx
    simp [(hp.charge _).2.1] at hx
    rw [hx]
    by_cases ht : x t <;> simp [ht]
  apply strict_of_dense k P ap q hq rq base {b | ∃ a t, b = i a ⊓ k t}
  · intro b hb
    obtain ⟨a,t,n,l⟩ := dense b hb
    exact ⟨_,⟨a,t,rfl⟩,n,l⟩
  rintro _ ⟨a,t,rfl⟩
  rw [proj_cut k P ap,correct]
  filter_upwards [cut a t,hp.support a] with x hx ex
  change 0 < p x a ↔ x (g (r a)) at ex
  rw [hx,InfHomClass.map_inf]
  change (0 < if (id x) t then p x a else 0) ↔ x (g (r a)) ∧ x t
  by_cases ht : x t <;> simp [ht,ex]

open Classical in
theorem strict_square (f : BoundedLatticeHom M A) (g : BoundedLatticeHom M W)
    (i : BoundedLatticeHom A B) (k : BoundedLatticeHom W B)
    (r : A → M) (s : W → M) (P : B → W)
    (ar : GaloisConnection r f) (as' : GaloisConnection s g) (ap : GaloisConnection P k)
    (correct : ∀ a, P (i a) = g (r a))
    (dense : ∀ b : B, b ≠ ⊥ → ∃ a t, i a ⊓ k t ≠ ⊥ ∧ i a ⊓ k t ≤ b)
    (p : Point M → A → ℝ≥0∞) (hp : StrictName r p) :
    ∃ q : Point W → B → ℝ≥0∞, StrictName P q ∧
      (∀ a, ∀ᶠ x in residual (Point W), q x (i a) = p (stonePull g x) a) ∧
      ∀ a t, ∀ᶠ x in residual (Point W),
        q x (i a ⊓ k t) = if x t then p (stonePull g x) a else 0 := by
  exact strict_push f g i k r s P ar as' ap correct dense (fun x => p (stonePull g x))
    ⟨fun x => hp.charge _,fun a => readable_pull g s as' (hp.read a),
      fun a => (residual_pull g s as').eventually (hp.support a)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest
