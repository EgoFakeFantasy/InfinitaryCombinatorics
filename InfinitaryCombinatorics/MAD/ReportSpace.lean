import InfinitaryCombinatorics.MAD.ConvergenceChecks
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff

/-!
# A space for reporting a dependent limit

There are isolated indices, a copy of the base and one fibre over
each base point. A fibre has a Boolean flag and a value. The inactive
value is fixed to the initial term of its sequence. On the isolated
indices the flag at y records membership in the chosen trace P y.

The topology is induced by the base, singleton tests on the indices
and all the fibre readings. The traces need not be disjoint.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Topology
open scoped Classical

structure ReportData {K : Type} (V : K → Type) where
  u : ℕ → K
  v : ∀ y, ℕ → V y
  P : K → Set ℕ

namespace ReportData
variable {K : Type} {V : K → Type}

inductive Point (d : ReportData V) where
  | isolated (n : ℕ)
  | old (y : K)
  | fresh (y : K) (t : V y)

variable (d : ReportData V)

def base : d.Point → K
  | .isolated n => d.u n
  | .old y => y
  | .fresh y _ => y

def signal : d.Point → ℕ → Bool
  | .isolated m, n => decide (m = n)
  | .old _, _ => false
  | .fresh _ _, _ => false

def head (p : d.Point) : K × (ℕ → Bool) := (d.base p,d.signal p)

noncomputable def reading (y : K) : d.Point → Bool × V y
  | .isolated n => if n ∈ d.P y then (true,d.v y n) else (false,d.v y 0)
  | .old _ => (false,d.v y 0)
  | .fresh z t => if eq : z = y then (true,eq ▸ t) else (false,d.v y 0)

noncomputable def code (p : d.Point) : (K × (ℕ → Bool)) × (∀ y, Bool × V y) :=
  (d.head p,fun y => d.reading y p)

/-- The prescribed sequence in the new factor. -/
def seq (n : ℕ) : d.Point := .isolated n

/-- Isolated indices and old points do not issue reports. -/
def report : d.Point → Option (Σ y, V y)
  | .fresh y t => some ⟨y,t⟩
  | _ => none

theorem signal_true (p : d.Point) (n : ℕ) :
    d.signal p n = true ↔ p = .isolated n := by
  cases p <;> simp [signal]

theorem reading_off (y : K) (p : d.Point) (h : (d.reading y p).1 = false) :
    d.reading y p = (false,d.v y 0) := by
  cases p with
  | old => rfl
  | isolated n =>
    by_cases m : n ∈ d.P y <;> simp [reading,m] at h ⊢
  | fresh z t =>
    by_cases e : z = y
    · subst z
      simp [reading] at h
    simp [reading,e]

theorem reading_fresh (y : K) (t : V y) :
    d.reading y (.fresh y t) = (true,t) := by simp [reading]

theorem reading_isolated (y : K) (n : ℕ) :
    (d.reading y (d.seq n)).1 = true ↔ n ∈ d.P y := by
  by_cases h : n ∈ d.P y <;> simp [seq,reading,h]

theorem code_injective : Function.Injective d.code := by
  intro p q h
  have eq : d.base p = d.base q := congrArg (fun c => c.1.1) h
  have sig (n : ℕ) : d.signal p n = d.signal q n := congrArg (fun c => c.1.2 n) h
  have val (y : K) : d.reading y p = d.reading y q := congrArg (fun c => c.2 y) h
  cases p with
  | isolated n => exact ((d.signal_true q n).mp ((sig n).symm.trans
      ((d.signal_true _ n).mpr rfl))).symm
  | old y =>
    cases q with
    | isolated n => exact (d.signal_true _ n).mp ((sig n).trans ((d.signal_true _ n).mpr rfl))
    | old z =>
      change y = z at eq
      cases eq
      rfl
    | fresh z t =>
      change y = z at eq
      cases eq
      have v := val y
      simp [reading] at v
  | fresh y t =>
    cases q with
    | isolated n => exact (d.signal_true _ n).mp ((sig n).trans ((d.signal_true _ n).mpr rfl))
    | old z =>
      have v := val y
      simp [reading] at v
    | fresh z w =>
      change y = z at eq
      cases eq
      have v := val y
      rw [d.reading_fresh,d.reading_fresh] at v
      exact congrArg (Point.fresh (d := d) y) (congrArg Prod.snd v)

variable [TopologicalSpace K] [∀ y, TopologicalSpace (V y)]

noncomputable instance : TopologicalSpace d.Point :=
  TopologicalSpace.induced d.code inferInstance

theorem embedding : IsEmbedding d.code := d.code_injective.isEmbedding_induced

instance [T2Space K] [∀ y, T2Space (V y)] : T2Space d.Point := d.embedding.t2Space

theorem continuous_head : Continuous d.head := d.embedding.continuous.fst

theorem continuous_reading (y : K) : Continuous (d.reading y) :=
  (continuous_apply (A := fun z => Bool × V z) y).comp d.embedding.continuous.snd

theorem continuous_signal (n : ℕ) : Continuous (fun p => d.signal p n) :=
  (continuous_apply (A := fun _ : ℕ => Bool) n).comp d.continuous_head.snd

theorem isOpen_isolated (n : ℕ) : IsOpen ({d.seq n} : Set d.Point) := by
  have eq : ({d.seq n} : Set d.Point) = (fun p => d.signal p n) ⁻¹' {true} := by
    ext p
    exact (d.signal_true p n).symm
  rw [eq]
  exact (isOpen_discrete _).preimage (d.continuous_signal n)

theorem isClopen_fibre (y : K) : IsClopen {p : d.Point | (d.reading y p).1 = true} :=
  (isClopen_discrete ({true} : Set Bool)).preimage (d.continuous_reading y).fst

end ReportData
end InfinitaryCombinatorics.MADTheory
