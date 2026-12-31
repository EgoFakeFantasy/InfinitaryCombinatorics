import Formalizations.UniversalNull.ScaleLanguage
import Formalizations.UniversalNull.InternalWindows

/-! Canonical names for the order, addition graph, and dyadic
precisions. Every graph is an ordinary set in the Boolean model. -/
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

abbrev ratName (B : Type u) [CompleteBooleanAlgebra B] : ℚ → Name B := letter B
abbrev rationalName (B : Type u) [CompleteBooleanAlgebra B] := packet (ratName B)

def ltName (B : Type u) [CompleteBooleanAlgebra B] :=
  testGrid (ratName B) (ratName B) (· < ·)

def sumName (B : Type u) [CompleteBooleanAlgebra B] :=
  testGrid (fun i : ℚ × ℚ => namePair (ratName B i.1) (ratName B i.2))
    (ratName B) (fun i z => i.1 + i.2 = z)

def halfName (B : Type u) [CompleteBooleanAlgebra B] :=
  testGrid (checkNat : ℕ → Name B) (ratName B) (fun n q => precision n = q)

variable (U : Viewer B)

theorem Viewer.rat_in (q : ℚ) :
    U.model.mem (U.proj (ratName B q)) (U.proj (rationalName B)) := packet_in _ _ _

theorem Viewer.rat_eq (q r : ℚ) :
    U.proj (ratName B q) = U.proj (ratName B r) ↔ q = r :=
  (letter_inj (J := ℚ) U).eq_iff

theorem Viewer.rat_ext (q r : ℚ) :
    (∀ x, U.model.mem x (U.proj (ratName B q)) ↔
      U.model.mem x (U.proj (ratName B r))) ↔ q = r :=
  ⟨fun h => (U.rat_eq q r).mp (U.extensional.eq_of_same_members _ _ h),
    fun e => e ▸ fun _ => Iff.rfl⟩

theorem Viewer.lt_iff (q r : ℚ) :
    EdgeRel_d U.model (U.proj (ltName B)) (U.proj (ratName B q))
      (U.proj (ratName B r)) ↔ q < r :=
  testGrid_iff (SeparatedNames.letter B ℚ) (SeparatedNames.letter B ℚ) (· < ·) q r U

theorem Viewer.sum_iff (q r s : ℚ) :
    TernaryRel_d U.model (U.proj (sumName B)) (U.proj (ratName B q))
      (U.proj (ratName B r)) (U.proj (ratName B s)) ↔ q + r = s := by
  rw [ternary_proj]
  exact testGrid_iff ((SeparatedNames.letter B ℚ).pair (SeparatedNames.letter B ℚ))
    (SeparatedNames.letter B ℚ) (fun i z => i.1 + i.2 = z) (q,r) s U

theorem Viewer.half_iff (n : ℕ) (q : ℚ) :
    EdgeRel_d U.model (U.proj (halfName B)) (U.proj (checkNat n))
      (U.proj (ratName B q)) ↔ precision n = q :=
  testGrid_iff (checkNat_separated B) (SeparatedNames.letter B ℚ)
    (fun n q => precision n = q) n q U

theorem Viewer.next_iff (n m : ℕ) :
    NextIndex_d U.model (U.proj (checkNat n)) (U.proj (checkNat m)) ↔ m = n+1 := by
  constructor
  · rintro ⟨k,h⟩
    have a := (U.mem_check _ _).mp k
    have b : ¬ n + 1 < m := fun l => h _ (U.lt_check l) (U.lt_check (Nat.lt_succ_self n))
    omega
  rintro rfl
  refine ⟨U.lt_check n.lt_succ_self,fun t l p => ?_⟩
  obtain ⟨i,m,rfl⟩ := U.check_cases l
  have a := (U.mem_check _ _).mp p
  omega

theorem every_rat (h : ∀ x : Name B, Visible (fun U => R U (U.proj x)))
    (t : ∀ i, ∀ U : Viewer B, R U (U.proj (ratName B i))) :
    ∀ U : Viewer B, ∀ x, U.model.mem x (U.proj (rationalName B)) → R U x :=
  every_packet _ h t

theorem every_index (h : ∀ x : Name B, Visible (fun U => R U (U.proj x)))
    (t : ∀ i, ∀ U : Viewer B, R U (U.proj (checkNat i))) :
    ∀ U : Viewer B, ∀ x, U.model.mem x (U.proj omegaPacket) → R U x :=
  every_packet _ h t

macro "rat_view " x:ident : tactic => `(tactic|
  (apply every_rat
   · intro; visible_names
   intro $x:ident))

macro "index_view " x:ident : tactic => `(tactic|
  (apply every_index
   · intro; visible_names
   intro $x:ident))

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
