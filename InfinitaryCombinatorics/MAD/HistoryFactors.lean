import InfinitaryCombinatorics.MAD.ReportStep
import InfinitaryCombinatorics.MAD.ProductNumbers

/-!
# Spaces, sequences and reports for a history-dependent question

All factor spaces and product indices stay in Type 0. The alphabet of
reports can be larger. In particular, a question may carry its own
space, topology and sequence, or be named by a small external label.
-/

namespace InfinitaryCombinatorics.MADTheory.History
open Set Filter Topology TopologicalSpace
universe u

inductive Kind where
  | countablyCompact
  | compact
  | zeroCompact
  deriving DecidableEq

/-- The three choices all include first countability and Hausdorffness. -/
structure Fits (k : Kind) (X : Type) (T : TopologicalSpace X) : Prop where
  first : @FirstCountableTopology X T
  separated : @T2Space X T
  countable : @CountablyCompactSpace X T
  compact : k ≠ .countablyCompact → @CompactSpace X T
  zero : k = .zeroCompact → @ZeroDimensionalSpace X T

variable {k : Kind}

theorem fits_countablyCompact (X : Type) (T : TopologicalSpace X) :
    Fits .countablyCompact X T ↔ FirstCountableCountablyCompactT2 X T := by
  exact ⟨fun h => ⟨h.first,h.countable,h.separated⟩,
    fun h => ⟨h.1,h.2.2,h.2.1,fun ne => (ne rfl).elim,fun e => by cases e⟩⟩

theorem fits_compact (X : Type) (T : TopologicalSpace X) :
    Fits .compact X T ↔ FirstCountableCompactT2 X T := by
  refine ⟨fun h => ⟨h.first,h.compact (by decide),h.separated⟩,fun h => ?_⟩
  let : TopologicalSpace X := T
  let : CompactSpace X := h.2.1
  exact ⟨h.1,h.2.2,inferInstance,fun _ => h.2.1,fun e => by cases e⟩

theorem fits_zeroCompact (X : Type) (T : TopologicalSpace X) :
    Fits .zeroCompact X T ↔ FirstCountableCompactT2 X T ∧ @ZeroDimensionalSpace X T := by
  refine ⟨fun h => ⟨⟨h.first,h.compact (by decide),h.separated⟩,h.zero rfl⟩,fun h => ?_⟩
  let : TopologicalSpace X := T
  let : CompactSpace X := h.1.2.1
  exact ⟨h.1.1,h.1.2.2,inferInstance,fun _ => h.1.2.1,fun _ => h.2⟩

private theorem pi_zero {A : Type} (X : A → Type) [∀ a, TopologicalSpace (X a)]
    [∀ a, ZeroDimensionalSpace (X a)] : ZeroDimensionalSpace (∀ a, X a) := by
  refine ZeroDimensionalSpace.of_isTopologicalBasis ?_
    (isTopologicalBasis_pi (fun a => isTopologicalBasis_isClopen (X := X a)))
  rintro _ ⟨U,F,h,rfl⟩
  exact ⟨isClosed_set_pi (fun a ha => (show IsClopen (U a) from h a ha).isClosed),
    isOpen_set_pi F.finite_toSet (fun a ha => (show IsClopen (U a) from h a ha).isOpen)⟩

theorem Fits.pi {A : Type} [Countable A] (X : A → Type) [t : ∀ a, TopologicalSpace (X a)]
    (valid : ∀ a, Fits k (X a) (t a)) : Fits k (∀ a, X a) inferInstance := by
  let : ∀ a, FirstCountableTopology (X a) := fun a => (valid a).first
  let : ∀ a, T2Space (X a) := fun a => (valid a).separated
  let : ∀ a, CountablyCompactSpace (X a) := fun a => (valid a).countable
  let : ∀ a, SeqCompactSpace (X a) := fun _ => inferInstance
  let : SeqCompactSpace (∀ a, X a) := seqCompactSpace_countable_pi X
  refine ⟨inferInstance,inferInstance,inferInstance,fun h => ?_,fun h => ?_⟩
  · let : ∀ a, CompactSpace (X a) := fun a => (valid a).compact h
    infer_instance
  let : ∀ a, ZeroDimensionalSpace (X a) := fun a => (valid a).zero h
  exact pi_zero X

/-- A single question with the sequence whose limit is requested. -/
structure Test (k : Kind) where
  X : Type
  top : TopologicalSpace X
  fits : Fits k X top
  seq : ℕ → X

namespace Test
variable (q : Test k)

def limits (S : Set ℕ) (x : q.X) : Prop := S ∈ @convergenceClass q.X q.top q.seq x

def converges (S : Set ℕ) : Prop := ∃ x, q.limits S x

/-- This default makes the formal history total even when a question
has no limit. In the correctness proof every actual question has a limit. -/
noncomputable def answer (S : Set ℕ) : q.X := by
  classical
  exact if h : q.converges S then h.choose else q.seq 0

theorem limits_answer {S : Set ℕ} (h : q.converges S) : q.limits S (q.answer S) := by
  classical
  simpa only [answer,dite_eq_left h] using h.choose_spec

theorem answer_eq {S : Set ℕ} (inf : S.Infinite) {x : q.X} (h : q.limits S x) :
    q.answer S = x := by
  let : TopologicalSpace q.X := q.top
  let : T2Space q.X := q.fits.separated
  exact convergenceClass_unique (u := q.seq) inf (q.limits_answer ⟨x,h⟩) h

end Test

/-- A predetermined coordinate may stay silent at some of its points. -/
structure Probe (k : Kind) (Y : Type u) where
  test : Test k
  report : test.X → Option Y

variable {Y : Type u} {A : Type}

noncomputable def Probe.read (p : Probe k Y) (S : Set ℕ) : Option Y :=
  p.report (p.test.answer S)

def Reports (p : A → Probe k Y) (S : Set ℕ) (y : Y) : Prop :=
  (∃ a, (p a).read S = some y) ∧ ∀ a, (p a).read S = none ∨ (p a).read S = some y

/-- Convergence on one set of indices commutes with arbitrary products. -/
theorem convergenceClass_pi {X : A → Type} [∀ a, TopologicalSpace (X a)]
    {w : ℕ → ∀ a, X a} {p : ∀ a, X a} {S : Set ℕ} :
    S ∈ convergenceClass w p ↔ ∀ a, S ∈ convergenceClass (fun n => w n a) (p a) := by
  constructor
  · intro h a W hw
    exact h _ (tendsto_def.mp ((continuous_apply (A := X) a).tendsto p) W hw)
  intro h
  apply (FreeUltra.shadow_subset_limitLocus (u := w) (x := p) (s := S)).mp
  intro r hr
  apply FreeUltra.mem_limitLocus.mpr
  apply tendsto_pi_nhds.mpr
  intro a
  exact FreeUltra.mem_limitLocus.mp
    (((FreeUltra.shadow_subset_limitLocus (u := fun n => w n a) (x := p a) (s := S)).mpr
      (h a)) hr)

end InfinitaryCombinatorics.MADTheory.History
