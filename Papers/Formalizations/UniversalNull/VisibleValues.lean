import Formalizations.UniversalNull.LevelEquivalence
import InfinitaryCombinatorics.Forcing.Boolean.Reading
import YesMetaZFC.SetTheory.Kuratowski
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.Tactic.Witness.Standard

/-! Calculus for the full Boolean-valued hierarchy, using the
repository's truth lemma. A predicate is visible when it is read
by one element of the algebra for every ultrafilter simultaneously. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)

variable {B : Type u} [CompleteBooleanAlgebra B]

abbrev Viewer (B : Type u) [CompleteBooleanAlgebra B] := Boolean.Point B

def Visible (P : Viewer B → Prop) : Prop := ∃ b, Reads b P

def Under (v : B) (P : Viewer B → Prop) : Prop := ∀ U, U.holds v → P U

def valOf (P : Viewer B → Prop) : B := sSup {b | Reads b P}

variable {P T : Viewer B → Prop} {v a b : B} {I : Type u} {J : Type}
    {R : (U : Viewer B) → U.model.Domain → Prop}

theorem value_unique (h : Reads a P) (k : Reads b P) : a = b :=
  le_antisymm (Boolean.le_of_points fun U e => (k U).mpr ((h U).mp e))
    (Boolean.le_of_points fun U e => (h U).mpr ((k U).mp e))

theorem value_eq (h : Reads b P) : valOf P = b :=
  le_antisymm (sSup_le fun _ k => (value_unique k h).le) (le_sSup h)

theorem Visible.read (h : Visible P) : Reads (valOf P) P := by
  obtain ⟨b,g⟩ := h
  rw [value_eq g]
  exact g

theorem Visible.congr (h : Visible P) (e : ∀ U, P U ↔ T U) : Visible T :=
  ⟨_,h.read.congr e⟩

theorem Visible.rel (f g : Name B) :
    Visible (fun U => U.model.mem (U.proj f) (U.proj g)) :=
  ⟨_,Reads.mem _ _⟩

theorem Visible.equal (f g : Name B) :
    Visible (fun U => U.proj f = U.proj g) :=
  ⟨Name.eqv f g,fun U => (U.eq f g).symm⟩

theorem Visible.neg (h : Visible P) : Visible (fun U => ¬ P U) := ⟨_,h.read.neg⟩

theorem Visible.conj (h : Visible P) (k : Visible T) : Visible (fun U => P U ∧ T U) :=
  ⟨_,h.read.conj k.read⟩

theorem Visible.disj (h : Visible P) (k : Visible T) : Visible (fun U => P U ∨ T U) :=
  ⟨valOf P ⊔ valOf T,fun U => (U.sup _ _).trans (or_congr (h.read U) (k.read U))⟩

theorem Visible.imp (h : Visible P) (k : Visible T) : Visible (fun U => P U → T U) :=
  ⟨_,h.read.imp k.read⟩

theorem Visible.iff (h : Visible P) (k : Visible T) : Visible (fun U => P U ↔ T U) :=
  ((h.imp k).conj (k.imp h)).congr (fun _ => iff_def.symm)

theorem Visible.all (h : ∀ x : Name B, Visible (fun U => R U (U.proj x))) :
    Visible (fun U => ∀ x, R U x) :=
  ⟨_,Reads.all (p := fun x => valOf (fun U => R U (U.proj x))) (R := R) fun x => (h x).read⟩

theorem Visible.ex (h : ∀ x : Name B, Visible (fun U => R U (U.proj x))) :
    Visible (fun U => ∃ x, R U x) :=
  ⟨_,Reads.ex (p := fun x => valOf (fun U => R U (U.proj x))) (R := R) fun x => (h x).read⟩

theorem under_iff (h : Reads b P) : Under v P ↔ v ≤ b :=
  ⟨fun t => Boolean.le_of_points fun U e => (h U).mpr (t U e),
    fun t U e => (h U).mp (U.mono e t)⟩

theorem Visible.under (h : Visible P) : Under v P ↔ v ≤ valOf P := under_iff h.read

theorem under_congr (e : ∀ U, P U ↔ T U) : Under v P ↔ Under v T :=
  ⟨fun p U h => (e U).mp (p U h),fun p U h => (e U).mpr (p U h)⟩

theorem Under.mono (h : Under v P) (l : b ≤ v) : Under b P :=
  fun U e => h U (U.mono e l)

theorem under_and : Under v (fun U => P U ∧ T U) ↔ Under v P ∧ Under v T :=
  ⟨fun h => ⟨fun U e => (h U e).1,fun U e => (h U e).2⟩,
    fun h U e => ⟨h.1 U e,h.2 U e⟩⟩

theorem under_imp (g : Visible P) :
    Under v (fun U => P U → T U) ↔ ∀ p ≤ v, Under p P → Under p T := by
  refine ⟨fun h p l s U e => h U (U.mono e l) (s U e),fun h U e k => ?_⟩
  exact h (v ⊓ valOf P) inf_le_left (g.under.mpr inf_le_right)
    U ((U.inf _ _).mpr ⟨e,(g.read U).mpr k⟩)

theorem under_ex (h : ∀ x : Name B, Visible (fun U => R U (U.proj x))) :
    Under v (fun U => ∃ x, R U x) ↔ ∃ x : Name B, Under v (fun U => R U (U.proj x)) := by
  let p (x : Name B) := valOf fun U => R U (U.proj x)
  have k (x) : Reads (p x) (fun U => R U (U.proj x)) := (h x).read
  obtain ⟨x,e⟩ := Boolean.maximum p (Reads.respects (p := p) (R := R) k)
  refine ⟨fun a => ⟨x,(under_iff (k x)).mpr ?_⟩,?_⟩
  · rw [e]
    exact (under_iff (Reads.ex (R := R) k)).mp a
  rintro ⟨y,s⟩ U t
  exact ⟨_,s U t⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
