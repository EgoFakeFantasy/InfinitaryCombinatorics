import InfinitaryCombinatorics.Forcing.Boolean.ZFC
import InfinitaryCombinatorics.Forcing.Boolean.Cover

/-! Computing bounded quantifiers over external lists of names. The quotient
may contain mixed elements. Fullness is used *before* reducing to the list. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC.SetTheory Definitional.Project
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B]

def Reads (b : B) (P : Point B → Prop) : Prop := ∀ U, U.holds b ↔ P U

namespace Reads
variable {a b : B} {P Q : Point B → Prop}

theorem congr (h : Reads a P) (e : ∀ U, P U ↔ Q U) : Reads a Q :=
  fun U => (h U).trans (e U)

theorem neg (h : Reads a P) : Reads aᶜ (fun U => ¬ P U) :=
  fun U => (U.compl _).trans (not_congr (h U))

theorem conj (h : Reads a P) (k : Reads b Q) : Reads (a ⊓ b) (fun U => P U ∧ Q U) :=
  fun U => (U.inf _ _).trans (and_congr (h U) (k U))

theorem imp (h : Reads a P) (k : Reads b Q) : Reads (a ⇨ b) (fun U => P U → Q U) :=
  fun U => (U.imp _ _).trans (imp_congr (h U) (k U))

theorem mem (x y : Name B) :
    Reads (Name.mem x y) (fun U => U.model.mem (U.proj x) (U.proj y)) :=
  fun U => (U.mem x y).symm

variable {p : Name B → B} {R : (U : Point B) → U.model.Domain → Prop}

theorem respects (h : ∀ x, Reads (p x) (fun U => R U (U.proj x))) (x y : Name B) :
    Name.eqv x y ⊓ p x ≤ p y := by
  apply le_of_points
  intro U hu
  rw [U.inf, ← U.eq, h x] at hu
  exact (h y U).mpr ((congrArg (R U) hu.1).mp hu.2)

theorem all (h : ∀ x, Reads (p x) (fun U => R U (U.proj x))) :
    Reads (⨅ x, p x) (fun U => ∀ x, R U x) := by
  intro U
  dsimp only
  rw [U.meet p (respects h), U.onto.forall]
  exact forall_congr' fun x => h x U

theorem ex (h : ∀ x, Reads (p x) (fun U => R U (U.proj x))) :
    Reads (⨆ x, p x) (fun U => ∃ x, R U x) := by
  intro U
  dsimp only
  rw [U.join p (respects h), U.onto.exists]
  exact exists_congr fun x => h x U

theorem boundedEx (f : I → Name B) (w : I → B)
    (h : ∀ x, Reads (p x) (fun U => R U (U.proj x))) :
    Reads (⨆ i, w i ⊓ p (f i))
      (fun U => ∃ x, U.model.mem x (U.proj (.mk I f w)) ∧ R U x) := by
  have e : (⨆ i, w i ⊓ p (f i)) = ⨆ x, Name.mem x (.mk I f w) ⊓ p x := by
    apply le_antisymm
    · refine iSup_le fun i => le_iSup_of_le (f i) (inf_le_inf_right _ ?_)
      exact le_iSup_of_le i (by simp [Name.weight, Name.child])
    · refine iSup_le fun x => ?_
      rw [Name.mem, iSup_inf_eq]
      refine iSup_le fun i => le_iSup_of_le i ?_
      rw [inf_assoc]
      exact inf_le_inf_left _ (respects h x (f i))
  rw [e]
  exact ex (R := fun U x => U.model.mem x (U.proj (.mk I f w)) ∧ R U x)
    fun x => (mem x _).conj (h x)

theorem someOf (f : I → Name B) (h : ∀ x, Reads (p x) (fun U => R U (U.proj x))) :
    Reads (⨆ i, p (f i)) (fun U => ∃ x, U.model.mem x (U.proj (family f)) ∧ R U x) := by
  simpa only [top_inf_eq, family] using boundedEx f (fun _ => ⊤) h

theorem allOf (f : I → Name B) (h : ∀ x, Reads (p x) (fun U => R U (U.proj x))) :
    Reads (⨅ i, p (f i)) (fun U => ∀ x, U.model.mem x (U.proj (family f)) → R U x) := by
  have k := (someOf f (R := fun U x => ¬ R U x) (p := fun x => (p x)ᶜ)
    (fun x => (h x).neg)).neg
  simpa only [compl_iSup, compl_compl, not_exists, not_and, not_not] using k

end Reads

theorem Point.in_family (U : Point B) (f : I → Name B) (i : I) :
    U.model.mem (U.proj (f i)) (U.proj (family f)) := by
  rw [U.mem, mem_family]
  exact U.mono U.top (le_iSup_of_le i (Name.refl _).ge)

end InfinitaryCombinatorics.Forcing.Boolean
