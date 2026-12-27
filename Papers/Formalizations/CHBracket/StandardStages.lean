import Formalizations.CHBracket.SupplyConsistency

/-!
# Reading the rank segment and the natural numbers in the set universe
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Standard
open CountableModels Reflection

abbrev zf := ZFC.models_zf_l sets_zfc
abbrev pairs := kp_pair_l (ZF.modelsKP zf)
variable {κ : Cardinal.{0}}

theorem layer (α : Ordinal.{0}) (V : Z) :
    V_d pairs α.toZFSet V ↔ V = ZFSet.vonNeumann α := by
  induction α using (wellFounded_lt (α := Ordinal.{0})).induction generalizing V with
  | h α ih =>
    have o := ordinal (ZF.modelsKP zf) ((ord_iff _).mpr (ZFSet.isOrdinal_toZFSet α))
    obtain ⟨B,b⟩ := ZF.v_exists_l pairs zf o
    have eq : B = ZFSet.vonNeumann α := by
      apply ZFSet.ext
      intro x
      refine (ZF.v_unfold_l pairs zf b x).trans (Iff.trans ?_ ZFSet.mem_vonNeumann'.symm)
      constructor
      · rintro ⟨y,Y,m,t,s⟩
        obtain ⟨β,q,rfl⟩ := Ordinal.mem_toZFSet_iff.mp m
        obtain rfl := (ih β q Y).mp t
        exact ⟨_,q,fun {_} h => s _ h⟩
      rintro ⟨β,q,s⟩
      exact ⟨_,_,Ordinal.toZFSet_mem_toZFSet_iff.mpr q,
        (ih β q _).mpr rfl,fun _ t => s t⟩
    exact ⟨fun v => (ZF.v_unique_l pairs zf v b).trans eq,fun e => e.symm ▸ eq ▸ b⟩

abbrev omega : Z := Ordinal.omega0.toZFSet
abbrev num (n : ℕ) : Z := Ordinal.toZFSet n

def naturals : Listing ℕ omega where
  f := num
  inj := Ordinal.toZFSet_injective.comp Nat.cast_injective
  mem x := by
    rw [Ordinal.mem_toZFSet_iff]
    constructor
    · rintro ⟨α,h,rfl⟩
      obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp h
      exact ⟨_,rfl⟩
    exact fun ⟨n,e⟩ => ⟨_,Ordinal.natCast_lt_omega0 n,e⟩

theorem succ (n : ℕ) : sets.SuccessorOf (num (n+1)) (num n) := by
  intro z
  change z ∈ num (n+1) ↔ _
  unfold num
  rw [Nat.cast_succ,Ordinal.toZFSet_add_one,ZFSet.mem_insert_iff,or_comm]
  exact or_congr Iff.rfl ⟨fun h => h ▸ (fun _ => Iff.rfl),sets_ext.eq_of_same_members _ _⟩

theorem omega_is : sets.IsOmega omega := by
  refine ⟨⟨⟨num 0,?_,naturals.here 0⟩,?_⟩,?_⟩
  · simp [num,sets]
  · intro x h
    obtain ⟨n,rfl⟩ := (naturals.mem _).mp h
    exact ⟨_,succ n,naturals.here _⟩
  intro X h x m
  obtain ⟨n,rfl⟩ := (naturals.mem _).mp m
  change num n ∈ (X : Z)
  clear m
  induction n with
  | zero =>
    obtain ⟨e,t,u⟩ := h.1
    have a : e = num 0 := by
      apply ZFSet.ext
      intro y
      simp only [num,Nat.cast_zero,Ordinal.toZFSet_zero]
      exact ⟨fun b => (t y b).elim,fun b => (ZFSet.notMem_empty _ b).elim⟩
    exact a ▸ u
  | succ n ih =>
    obtain ⟨y,t,u⟩ := h.2 _ ih
    exact sets_ext.eq_of_same_members _ _ (fun z => (t z).trans (succ n z).symm) ▸ u

theorem countable_iff (W : World) : OmegaClosed_d (S := sets) W.U omega ↔ W.omegaClosed := by
  constructor
  · intro h f m
    exact h _ (naturals.reads f) ((naturals.into _ _).mpr m)
  intro h R r i
  obtain ⟨f,rfl⟩ := naturals.recover r
  exact h f ((naturals.into _ _).mp i)

end Standard
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
