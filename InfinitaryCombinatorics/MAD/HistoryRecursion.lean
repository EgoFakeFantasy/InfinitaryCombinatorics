import InfinitaryCombinatorics.MAD.HistoryLayer

/-!
# Recursion on the question order

The recursion constructs only fixed tests and their report maps. A
second induction, after the common index set has been specified, proves
that the candidate transcript is correct at every stage.
-/

namespace InfinitaryCombinatorics.MADTheory.History
open Set Cardinal
universe u
variable {k : Kind} {Q : Type u} {D : Q → Test k} {I B : Type}

/-- Convergence of the one sequence in the actual fixed product. -/
def JointLimit {A : Type} (w : A → Test k) (S : Set ℕ) : Prop :=
  let _ : ∀ a, TopologicalSpace (w a).X := fun a => (w a).top
  ∃ p : ∀ a, (w a).X, S ∈ convergenceClass (fun n a => (w a).seq n) p

theorem jointLimit_iff {A : Type} {w : A → Test k} {S : Set ℕ} :
    JointLimit w S ↔ ∀ a, (w a).converges S := by
  let : ∀ a, TopologicalSpace (w a).X := fun a => (w a).top
  constructor
  · rintro ⟨p,lim⟩ a
    exact ⟨p a,convergenceClass_pi.mp lim a⟩
  intro h
  exact ⟨fun a => (w a).answer S,convergenceClass_pi.mpr fun a => (w a).limits_answer (h a)⟩

namespace Protocol
variable [LinearOrder I] [WellFoundedLT I] (P : Protocol D I)

theorem compile_layers (deps : P.CountableHistory)
    (tables : ∀ i : I, Tables B (Iio i × Slot B)) :
    ∃ G : I → Layer D B, ∀ S : Set ℕ, S.Infinite →
      (∀ i b, (G i b).test.converges S) →
        P.Solves S (P.play S) ∧ ∀ i, Reports (G i) S (P.play S i) := by
  classical
  let G : I → Layer D B := wellFounded_lt.fix fun i prev =>
    (P.build_layer deps i (tables i) (fun j => prev j.val j.property)).choose
  have step (i : I) : P.ValidLayer i (fun j => G j.val) (G i) := by
    have eq : G i = (P.build_layer deps i (tables i) (fun j => G j.val)).choose :=
      WellFounded.fix_eq _ _ _
    rw [eq]
    exact (P.build_layer deps i (tables i) _).choose_spec
  refine ⟨G,fun S inf lim => ?_⟩
  let Done (i : I) := (D (P.play S i).1).limits S (P.play S i).2 ∧
    Reports (G i) S (P.play S i)
  have all (i : I) : Done i := by
    refine wellFounded_lt.induction (C := Done) i ?_
    intro j ih
    exact step j S inf (fun a => lim a.val)
      (fun a => (ih a.val a.property).2) (lim j)
  exact ⟨fun i => ⟨P.legal_play S i,(all i).1⟩,fun i => (all i).2⟩

/-- A single fixed product works for every infinite index set. -/
def Compiled (μ : Cardinal.{0}) : Prop :=
  ∃ (A : Type) (w : A → Test k), #A ≤ μ ∧
    ∀ S : Set ℕ, S.Infinite → JointLimit w S → P.Solves S (P.play S)

theorem compile_of_tables {μ : Cardinal.{0}} (deps : P.CountableHistory)
    (tables : ∀ i : I, Tables B (Iio i × Slot B)) (size : #(I × Slot B) ≤ μ) :
    P.Compiled μ := by
  obtain ⟨G,valid⟩ := P.compile_layers deps tables
  refine ⟨I × Slot B,fun x => (G x.1 x.2).test,size,fun S inf lim => ?_⟩
  exact (valid S inf fun i b => jointLimit_iff.mp lim (i,b)).1

end Protocol
end InfinitaryCombinatorics.MADTheory.History
