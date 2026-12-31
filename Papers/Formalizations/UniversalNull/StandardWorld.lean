import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut
import Formalizations.UniversalNull.InternalWindows
import Formalizations.UniversalNull.ScaleLanguage
import Formalizations.UniversalNull.PlainGraphs

/-! Interpret an arbitrary window witness in a model with standard
natural numbers. The model need not contain every real of the ambient
universe. Only finite restrictions will be needed to recover clopens. -/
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

open YesMetaZFC.SetTheory.Internal

structure StandardWorld where
  model : Structure.{u}
  zfc : model.Models ZFC
  w : model.Domain
  P : model.Domain
  C : model.Domain
  E : model.Domain
  windows : Windows_d model w P C E
  standard : Omega_std_d (M := model) w

def Viewer.toWorld (U : Viewer Prop) : StandardWorld.{1} where
  model := U.model
  zfc := U.models_zfc
  w := U.proj omegaPacket
  P := U.proj (powerName Prop)
  C := U.proj (clopenName Prop)
  E := U.proj (windowName Prop ⊥)
  windows := U.windows
  standard := by
    intro i h
    obtain ⟨n,rfl⟩ := U.ordinary_nat h
    refine ⟨n,?_⟩
    clear h
    induction n with
    | zero => exact U.empty_check
    | succ n ih => exact ⟨_,ih,U.check_succ _⟩

variable (U : StandardWorld.{u})

theorem StandardWorld.kp : U.model.Models KP := ZF.modelsKP (ZFC.models_zf_l U.zfc)

theorem StandardWorld.extensional : Extensional U.model := U.zfc.1

def StandardWorld.nat (n : ℕ) : U.model.Domain := (num_exists_l U.kp n).choose

theorem StandardWorld.number (n : ℕ) : Num_d (M := U.model) n (U.nat n) :=
  (num_exists_l U.kp n).choose_spec

theorem StandardWorld.empty_check (i : U.model.Domain) :
    ¬ U.model.mem i (U.nat 0) := U.number 0 i

theorem StandardWorld.check_mem (n : ℕ) : U.model.mem (U.nat n) U.w :=
  num_mem_l U.extensional U.windows.1 (U.number n)

theorem StandardWorld.ordinary_nat {i} (h : U.model.mem i U.w) :
    ∃ n : ℕ, i = U.nat n := by
  obtain ⟨n,p⟩ := U.standard _ h
  exact ⟨n,num_unique_l U.extensional p (U.number n)⟩

theorem StandardWorld.check_cases {t : U.model.Domain} {n : ℕ}
    (h : U.model.mem t (U.nat n)) : ∃ i < n, t = U.nat i := by
  obtain ⟨i,p⟩ := (num_members_l U.extensional (U.number n)).mp h
  exact ⟨i.val,i.isLt,num_unique_l U.extensional p (U.number i.val)⟩

theorem StandardWorld.check_injective : Function.Injective U.nat := by
  rintro n m h
  exact num_injective_l U.kp (U.number n) (h.symm ▸ U.number m)

theorem StandardWorld.mem_check (m n : ℕ) : U.model.mem (U.nat m) (U.nat n) ↔ m < n :=
  num_lt_iff_l U.kp (U.number m) (U.number n)

theorem StandardWorld.lt_check {m n : ℕ} (h : m < n) :
    U.model.mem (U.nat m) (U.nat n) := (U.mem_check _ _).mpr h

theorem StandardWorld.next_iff (n m : ℕ) :
    NextIndex_d U.model (U.nat n) (U.nat m) ↔ m = n+1 := by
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

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
