import Formalizations.UniversalNull.IndexedRelations

/-! Clopen membership has a pointwise reading at every quotient
point. In particular the names of two distinct clopens are separated
even when the quotient has nonstandard integers. -/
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

def Viewer.stone (U : Viewer B) : Point B where
  toFun := U.holds
  map_sup' x y := propext (U.sup x y)
  map_inf' x y := propext (U.inf x y)
  map_top' := propext (iff_true_intro U.top)
  map_bot' := propext (iff_false_intro U.bot)

def plainBits (B : Type u) [CompleteBooleanAlgebra B] (x : Bits) : ℕ → B :=
  fun i => if x i then ⊤ else ⊥

theorem plainBits_point (w : Point B) (x : Bits) : pointName (plainBits B x) w = x := by
  funext n
  apply Bool.eq_iff_iff.mpr
  rw [pointName_bit]
  cases e : x n <;> simp [plainBits,e]

def windowSet (B : Type u) [CompleteBooleanAlgebra B] (W : Window) : RealFamily B where
  val x := inWindow x W
  change x y :=
    (inWindow_agree (le_sameBits.mp (le_refl (sameBits x y))) W).le.trans inf_le_right

def windowName (B : Type u) [CompleteBooleanAlgebra B] (W : Window) : Name B :=
  (windowSet B W).archive

def clopenName (B : Type u) [CompleteBooleanAlgebra B] : Name B := packet (windowName B)

variable (U : Viewer B)

theorem Viewer.bit_mem (x : ℕ → B) (n : ℕ) :
    U.model.mem (U.proj (checkNat n)) (U.proj (bitSet x)) ↔
      pointName x U.stone n = true := by
  rw [U.mem,bitSet_mem,pointName_bit]
  rfl

theorem Viewer.window_mem (x : ℕ → B) (W : Window) :
    U.model.mem (U.proj (bitSet x)) (U.proj (windowName B W)) ↔
      pointName x U.stone ∈ W :=
  ((windowSet B W).archive_point U x).trans (Set.ext_iff.mp (trace_window x W) U.stone)

theorem Viewer.ground_mem (x : Bits) (W : Window) :
    U.model.mem (U.proj (bitSet (plainBits B x))) (U.proj (windowName B W)) ↔
      x ∈ W := by
  rw [U.window_mem,plainBits_point]

theorem window_separated (B : Type u) [CompleteBooleanAlgebra B] :
    SeparatedNames (windowName B) := by
  intro V W T e
  apply SetLike.ext
  intro x
  rw [← V.ground_mem x W,← V.ground_mem x T]
  exact iff_of_eq (congrArg (V.model.mem _) e)

theorem Viewer.window_sub (W : Window) :
    U.model.MemberSubset (U.proj (windowName B W)) (U.proj (powerName B)) :=
  (windowSet B W).archive_sub U

theorem Viewer.check_cases {t : U.model.Domain} {n : ℕ}
    (h : U.model.mem t (U.proj (checkNat n))) :
    ∃ i < n, t = U.proj (checkNat i) := by
  induction n with
  | zero => exact (U.empty_check _ h).elim
  | succ n ih =>
    rw [checkNat,U.check_succ] at h
    rcases h with h|h
    · obtain ⟨i,k,t⟩ := ih h
      exact ⟨i,k.trans n.lt_succ_self,t⟩
    exact ⟨n,n.lt_succ_self,U.extensional.eq_of_same_members _ _ h⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
