import Formalizations.CHBracket.RelativeTableFormula
import Formalizations.CHBracket.RelativeArrays
import Formalizations.CHBracket.RelativeFailure

/-!
# Transfer for two arbitrary tests on enumerated conditions

Both formulas can have unbounded quantifiers. Their finite parameter
lists are independent. The second list belongs only to the first
ultrapower. The conclusion gives the exact complement of the
projection of the failure table as a member of the measure.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

namespace Power
variable {W : Frame (S := S) κ} (A : Power W.single) (B : Power W.double)
variable {n m : ℕ}

abbrev firstPoint : A.X.Domain := ⟨_,A.contains⟩

theorem first_in_second : S.mem A.firstImage B.U := by
  rw [← A.second_eq B]
  exact B.hit _

abbrev secondPoint : B.X.Domain := ⟨κ,B.tr _ (A.first_in_second B) _ A.moves⟩

def TestRow (p : BinarySchema n) (ρ : Env W.X n)
    (q : BinarySchema m) (η : Env A.X m) (i : S.Domain) : Prop :=
  ∃ h : S.mem i κ, ∃ x, ∃ b : S.mem x κ,
    p.denote ρ ⟨i,W.small h⟩ ⟨x,W.small b⟩ ∧
    q.denote η ⟨i,A.tr _ A.contains _ h⟩ ⟨x,A.tr _ A.contains _ b⟩

def TestHit (p : BinarySchema n) (ρ : Env W.X n)
    (q : BinarySchema m) (η : Env A.X m) (x : S.Domain) (b : S.mem x A.firstImage) : Prop :=
  p.denote (image_env_l A.j ρ) A.firstPoint ⟨x,A.image_down b⟩ ∧
    q.denote (image_env_l (A.sigma B) η) (A.secondPoint B)
      ⟨x,B.tr _ (A.first_in_second B) _ b⟩

theorem tests (p : BinarySchema n) (ρ : Env W.X n)
    (q : BinarySchema m) (η : Env A.X m) :
    ∃ (R : W.X.Domain) (T : A.X.Domain),
      (∀ i, S.mem i κ → (A.Fails R T i ↔ A.TestRow p ρ q η i)) ∧
      (∀ x (b : S.mem x A.firstImage),
        (Rd_entry_d κ x (A.j R).val ∧ Rd_entry_d κ x (A.sigma B T).val) ↔
          A.TestHit B p ρ q η x b) := by
  obtain ⟨R,h⟩ := schema_table W.base W.separation p ρ W.K W.K
  obtain ⟨T,t⟩ := schema_table (ZFCMinus.models_kp_l A.theory) A.inner_separation
    q η A.firstPoint A.firstPoint
  refine ⟨R,T,?_,?_⟩
  · intro i a
    have l (x) (b : S.mem x κ) :
        Rd_entry_d i x T.val ↔ q.denote η ⟨i,A.tr _ A.contains _ a⟩
          ⟨x,A.tr _ A.contains _ b⟩ :=
      (A.rd ⟨i,A.tr _ A.contains _ a⟩ ⟨x,A.tr _ A.contains _ b⟩ T).symm.trans ((t.2 _ _).trans ((and_iff_right a).trans (and_iff_right b)))
    constructor
    · rintro ⟨x,b,u,v⟩
      exact ⟨a,x,b,(W.rectangle h a b).mp u,(l x b).mp v⟩
    rintro ⟨_,x,b,u,v⟩
    exact ⟨x,b,(W.rectangle h a b).mpr u,(l x b).mpr v⟩
  intro x b
  let a : A.X.Domain := ⟨x,A.image_down b⟩
  let d : B.X.Domain := ⟨x,B.tr _ (A.first_in_second B) _ b⟩
  have s : (A.sigma B A.firstPoint).val = A.firstImage := A.sigma_moves B
  have k : B.X.mem (A.secondPoint B) (A.sigma B A.firstPoint) := by
    change S.mem κ (A.sigma B A.firstPoint).val
    rw [s]
    exact A.moves
  have y : B.X.mem d (A.sigma B A.firstPoint) := by
    change S.mem x (A.sigma B A.firstPoint).val
    rwa [s]
  have r := Matrix.image W.base.1 A.ext A.elementary p ρ h A.firstPoint A.moves a b
  have u := Matrix.image A.ext B.ext (W.right.elementary A B) q η t (A.secondPoint B) k d y
  exact and_congr ((A.rd A.firstPoint a (A.j R)).symm.trans r)
    ((B.rd (A.secondPoint B) d (A.sigma B T)).symm.trans u)

theorem test_collision (p : BinarySchema n) (ρ : Env W.X n)
    (q : BinarySchema m) (η : Env A.X m) :
    W.single.Big (A.TestRow p ρ q η) ↔ ∃ x, ∃ b : S.mem x A.firstImage, A.TestHit B p ρ q η x b := by
  obtain ⟨R,T,h,u⟩ := A.tests B p ρ q η
  rw [← W.single.congr h,A.collision B R T]
  exact exists_congr fun x =>
    ⟨fun ⟨b,t⟩ => ⟨b,(u _ b).mp t⟩,fun ⟨b,t⟩ => ⟨b,(u _ b).mpr t⟩⟩

theorem test_transfer (p : BinarySchema n) (ρ : Env W.X n)
    (q : BinarySchema m) (η : Env A.X m)
    (no : ∀ x, ∀ b : S.mem x A.firstImage, ¬ A.TestHit B p ρ q η x b) :
    ∃ L, S.mem L W.D ∧ ∀ i, S.mem i L ↔ S.mem i κ ∧ ¬ A.TestRow p ρ q η i := by
  obtain ⟨R,T,h,u⟩ := A.tests B p ρ q η
  obtain ⟨L,m,t⟩ := A.transfer B R T fun x b a l => no x b ((u _ b).mp ⟨a,l⟩)
  exact ⟨_,m,fun i => (t i).trans (and_congr_right fun b => not_congr (h _ b))⟩

end Power
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
