import Formalizations.UniversalNull.StandardWorld

/-! The trace on external bit sequences is injective on internal
subsets of the real space. Every finite bit pattern occurs. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
open MeasureTheory Filter Set SamplerState InfinitaryCombinatorics.Forcing
open scoped ENNReal Topology
universe u
open KeyFiltration DiagonalDensity

open scoped InfinitaryCombinatorics.Forcing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Forcing.Boolean (Name Reads)


open TopologicalSpace Cardinal SetIdeal Invariants

variable (U : StandardWorld.{u})

open Classical in
def StandardWorld.read (x : U.model.Domain) : Bits := fun n => decide (U.model.mem (U.nat n) x)

theorem StandardWorld.digit (x : U.model.Domain) (n : ℕ) :
    U.read x n = true ↔ U.model.mem (U.nat n) x := by
  simp [StandardWorld.read]

theorem StandardWorld.prefix_eq (k : ℕ) (x y : U.model.Domain) :
    SamePrefix_d U.model (U.nat k) x y ↔ SameThrough k (U.read x) (U.read y) := by
  have e n : (U.model.mem (U.nat n) x ↔ U.model.mem (U.nat n) y) ↔
      U.read x n = U.read y n := by
    rw [← U.digit,← U.digit,← Bool.eq_iff_iff]
  constructor
  · rintro ⟨a,b⟩ n l
    rcases l.eq_or_lt with rfl|t
    · exact (e _).mp a
    exact (e _).mp (b _ (U.lt_check t))
  intro g
  refine ⟨(e _).mpr (g _ le_rfl),fun i h => ?_⟩
  obtain ⟨n,l,rfl⟩ := U.check_cases h
  exact (e _).mpr (g _ l.le)

theorem StandardWorld.read_inj {x y} (a : U.model.mem x U.P) (b : U.model.mem y U.P)
    (e : U.read x = U.read y) : x = y := by
  apply U.extensional.eq_of_same_members
  intro i
  by_cases h : U.model.mem i U.w
  · obtain ⟨n,rfl⟩ := U.ordinary_nat h
    rw [← U.digit,← U.digit,e]
  exact iff_of_false (fun g => h (((U.windows.2.1 _).mp a) _ g))
    (fun g => h (((U.windows.2.1 _).mp b) _ g))

def StandardWorld.traceBits (X : U.model.Domain) : Set Bits :=
  {x | ∃ i, U.model.mem i U.P ∧ U.model.mem i X ∧ U.read i = x}

theorem StandardWorld.trace_mem {i} (a : U.model.mem i U.P) (X : U.model.Domain) :
    U.read i ∈ U.traceBits X ↔ U.model.mem i X := by
  refine ⟨?_,fun h => ⟨i,a,h,rfl⟩⟩
  rintro ⟨j,b,h,e⟩
  exact U.read_inj b a e ▸ h

theorem StandardWorld.finite_bits (x : Bits) (k : ℕ) :
    ∃ y, ∀ t, U.model.mem t y ↔ ∃ i < k, x i = true ∧ t = U.nat i := by
  induction k with
  | zero =>
    exact ⟨U.E,fun t => iff_of_false (U.windows.2.2.1 t)
      (fun ⟨_,l,_⟩ => (Nat.not_lt_zero _) l)⟩
  | succ k ih =>
    obtain ⟨y,h⟩ := ih
    by_cases a : x k = true
    · obtain ⟨z,e⟩ := KP.exists_insert U.kp y (U.nat k)
      refine ⟨z,fun t => (e t).trans ?_⟩
      rw [h]
      constructor
      · rintro (⟨i,l,b,f⟩|f)
        · exact ⟨i,by omega,b,f⟩
        exact ⟨k,k.lt_succ_self,a,f⟩
      rintro ⟨i,l,b,f⟩
      rcases (Nat.lt_succ_iff.mp l).eq_or_lt with rfl|d
      · exact Or.inr f
      exact Or.inl ⟨i,d,b,f⟩
    refine ⟨y,fun t => (h t).trans ?_⟩
    apply exists_congr
    intro i
    exact ⟨fun ⟨l,b,f⟩ => ⟨by omega,b,f⟩,fun ⟨l,b,f⟩ =>
      ⟨lt_of_le_of_ne (Nat.lt_succ_iff.mp l) (fun e => a (e ▸ b)),b,f⟩⟩

theorem StandardWorld.pattern (x : Bits) (k : ℕ) :
    ∃ y, U.model.mem y U.P ∧ ∀ i < k, U.read y i = x i := by
  obtain ⟨y,e⟩ := U.finite_bits x k
  refine ⟨y,(U.windows.2.1 y).mpr ?_,?_⟩
  · intro t ht
    obtain ⟨i,_,_,rfl⟩ := (e t).mp ht
    exact U.check_mem _
  intro i l
  rw [Bool.eq_iff_iff,U.digit,e]
  exact ⟨fun ⟨j,_,b,p⟩ => (U.check_injective p).symm ▸ b,fun b => ⟨i,l,b,rfl⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
