import Formalizations.UniversalNull.VisibleValues

/-! Members of a name may mix many indices. Quantifier reduction
uses the full truth lemma before restricting to the displayed list.
Small countable alphabets are lifted to the universe of the algebra. -/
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

variable {P T : Viewer B → Prop} {v a b : B} {I : Type u} {J : Type}
    {R : (U : Viewer B) → U.model.Domain → Prop}

def packet (f : J → Name B) : Name B :=
  Boolean.family (fun i : ULift.{u} J => f i.down)

def letter (B : Type u) [CompleteBooleanAlgebra B] (j : J) : Name B :=
  Name.tag (ULift.up j : ULift.{u} J)

theorem letter_inj (U : Viewer B) :
    Function.Injective (fun j : J => U.proj (letter B j)) := by
  intro i j e
  by_contra d
  have n : (ULift.up i : ULift.{u} J) ≠ ULift.up j := fun h => d (congrArg ULift.down h)
  have t := (U.eq (letter B i) (letter B j)).mp e
  rw [letter,letter,Name.tag_separated n] at t
  exact U.bot t

theorem packet_in (U : Viewer B) (f : J → Name B) (i : J) :
    U.model.mem (U.proj (f i)) (U.proj (packet f)) :=
  U.in_family (fun j : ULift.{u} J => f j.down) ⟨i⟩

theorem packet_all (f : J → Name B) {p : Name B → B}
    (k : ∀ x, Reads (p x) (fun U => R U (U.proj x))) :
    Reads (⨅ j, p (f j)) (fun U => ∀ x, U.model.mem x (U.proj (packet f)) → R U x) := by
  have e : (⨅ j, p (f j)) = ⨅ j : ULift.{u} J, p (f j.down) :=
    le_antisymm (le_iInf fun i => iInf_le _ i.down)
      (le_iInf fun i => iInf_le (fun i : ULift.{u} J => p (f i.down)) ⟨i⟩)
  rw [e]
  exact Reads.allOf _ (R := R) k

theorem packet_ex (f : J → Name B) {p : Name B → B}
    (k : ∀ x, Reads (p x) (fun U => R U (U.proj x))) :
    Reads (⨆ j, p (f j)) (fun U => ∃ x, U.model.mem x (U.proj (packet f)) ∧ R U x) := by
  have e : (⨆ j, p (f j)) = ⨆ j : ULift.{u} J, p (f j.down) :=
    le_antisymm (iSup_le fun i => le_iSup (fun i : ULift.{u} J => p (f i.down)) ⟨i⟩)
      (iSup_le fun i => le_iSup (fun j => p (f j)) i.down)
  rw [e]
  exact Reads.someOf _ (R := R) k

theorem under_packet (f : J → Name B)
    (h : ∀ x : Name B, Visible (fun U => R U (U.proj x))) :
    Under v (fun U => ∀ x, U.model.mem x (U.proj (packet f)) → R U x) ↔
      ∀ i, Under v (fun U => R U (U.proj (f i))) := by
  let p (x : Name B) := valOf fun U => R U (U.proj x)
  have k (x) : Reads (p x) (fun U => R U (U.proj x)) := (h x).read
  rw [under_iff (packet_all f (R := R) k),le_iInf_iff]
  exact forall_congr' fun i => (under_iff (k (f i))).symm

theorem under_family (f : I → Name B)
    (h : ∀ x : Name B, Visible (fun U => R U (U.proj x))) :
    Under v (fun U => ∀ x, U.model.mem x (U.proj (Boolean.family f)) → R U x) ↔
      ∀ i, Under v (fun U => R U (U.proj (f i))) := by
  let p (x : Name B) := valOf fun U => R U (U.proj x)
  have k (x) : Reads (p x) (fun U => R U (U.proj x)) := (h x).read
  rw [under_iff (Reads.allOf f (R := R) k),le_iInf_iff]
  exact forall_congr' fun i => (under_iff (k (f i))).symm

theorem compute_packet_ex (f : J → Name B) (d : J → B)
    (h : ∀ x : Name B, Visible (fun U => R U (U.proj x)))
    (g : ∀ i, Reads (d i) (fun U => R U (U.proj (f i)))) :
    Reads (⨆ i, d i) (fun U => ∃ x, U.model.mem x (U.proj (packet f)) ∧ R U x) := by
  let p (x : Name B) := valOf fun U => R U (U.proj x)
  have k (x) : Reads (p x) (fun U => R U (U.proj x)) := (h x).read
  have e : (⨆ i, d i) = ⨆ i, p (f i) := iSup_congr fun i => value_unique (g i) (k _)
  rw [e]
  exact packet_ex f (R := R) k

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
