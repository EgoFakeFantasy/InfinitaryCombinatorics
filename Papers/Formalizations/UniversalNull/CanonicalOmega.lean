import Formalizations.UniversalNull.CodedMembership

/-! Lift the numeral construction of Forcing.Boolean.Naturals to
the larger universe of the completion. Quantification over the
resulting omega includes mixtures of numerals. -/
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

def checkSucc (x : Name B) : Name B :=
  .mk (Option x.idx) (fun i => i.elim x x.child) (fun i => i.elim ⊤ x.weight)

def checkNat : ℕ → Name B
  | 0 => Boolean.family (fun i : PEmpty.{u+1} => i.elim)
  | n+1 => checkSucc (checkNat n)

def omegaPacket : Name B := packet checkNat

variable (U : Viewer B)

theorem Viewer.empty_check (x : U.model.Domain) : ¬ U.model.mem x (U.proj (checkNat 0)) := by
  obtain ⟨a,rfl⟩ := U.onto x
  rw [U.mem, checkNat, Boolean.mem_family]
  simp

theorem Viewer.check_succ (x : Name B) : U.model.SuccessorOf (U.proj (checkSucc x)) (U.proj x) := by
  intro y
  obtain ⟨a,rfl⟩ := U.onto y
  have e : Name.mem a (checkSucc x) = Name.mem a x ⊔ Name.eqv a x := by
    refine le_antisymm (iSup_le fun i => ?_) (sup_le (iSup_le fun i => ?_) ?_)
    · cases i with
      | none => exact inf_le_right.trans le_sup_right
      | some i => exact (le_iSup (fun j => x.weight j ⊓ Name.eqv a (x.child j)) i).trans le_sup_left
    · exact le_iSup_of_le (some i) le_rfl
    · exact le_iSup_of_le none (le_inf le_top le_rfl)
  rw [U.mem, e, U.sup, ← U.mem, ← U.eq]
  exact or_congr Iff.rfl ⟨fun h => h ▸ (fun _ => Iff.rfl), U.extensional.eq_of_same_members _ _⟩

theorem Viewer.lt_check {m n : ℕ} (h : m < n) : U.model.mem (U.proj (checkNat m)) (U.proj (checkNat n)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkNat, U.check_succ]
    rcases (Nat.lt_succ_iff.mp h).eq_or_lt with h|h
    · subst n
      exact Or.inr fun _ => Iff.rfl
    · exact Or.inl (ih h)

theorem Viewer.check_injective : Function.Injective (fun n => U.proj (checkNat n)) := by
  intro m n h
  have irr := KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l U.models_zfc))
  change U.proj (checkNat m) = U.proj (checkNat n) at h
  rcases lt_trichotomy m n with l|l|l
  · have k := U.lt_check l
    rw [h] at k
    exact (irr _ k).elim
  · exact l
  · have k := U.lt_check l
    rw [h] at k
    exact (irr _ k).elim

theorem Viewer.mem_check (m n : ℕ) : U.model.mem (U.proj (checkNat m)) (U.proj (checkNat n)) ↔ m < n := by
  refine ⟨fun h => ?_, U.lt_check⟩
  induction n with
  | zero => exact (U.empty_check _ h).elim
  | succ n ih =>
    rw [checkNat, U.check_succ] at h
    rcases h with h|h
    · exact Nat.lt_succ_of_lt (ih h)
    · exact Nat.lt_succ_iff.mpr (U.check_injective (U.extensional.eq_of_same_members _ _ h)).le

theorem Viewer.check_mem (n : ℕ) : U.model.mem (U.proj (checkNat n)) (U.proj omegaPacket) :=
  packet_in U checkNat n

theorem Viewer.omega_packet : U.model.IsOmega (U.proj omegaPacket) := by
  constructor
  · refine ⟨⟨_, U.empty_check, U.check_mem 0⟩, ?_⟩
    have h := packet_all (B := B) checkNat (p := fun x => Name.mem (checkSucc x) omegaPacket)
      (R := fun V x => ∃ y, V.model.SuccessorOf y x ∧ V.model.mem y (V.proj omegaPacket)) (by
        intro x V
        rw [← V.mem]
        refine ⟨fun h => ⟨_, Viewer.check_succ V x, h⟩, ?_⟩
        rintro ⟨y,hy,h⟩
        have e := V.extensional.eq_of_same_members y (V.proj (checkSucc x))
          fun z => (hy z).trans ((Viewer.check_succ V x z).symm)
        exact e ▸ h)
    apply (h U).mp
    refine U.mono U.top (le_iInf fun n => Boolean.le_of_points fun V _ => ?_)
    exact (V.mem _ _).mp (Viewer.check_mem V (n+1))
  · intro y
    obtain ⟨t,rfl⟩ := U.onto y
    let ρ : Boolean.Assignment B 1 := ⟨fun _ => t, fun _ => t⟩
    have r : Reads (Boolean.value ρ (Formula.isInductive (.bound 0)))
        (fun V => V.model.IsInductive (V.proj t)) := by
      intro V
      dsimp only
      rw [← V.truth, Formula.satisfies_isInductive_iff]
      rfl
    intro ht
    apply (packet_all checkNat (p := fun x => Name.mem x t)
      (R := fun V x => V.model.mem x (V.proj t)) (fun x => Reads.mem x t) U).mp
    refine U.mono ((r U).mpr ht) (le_iInf fun n => Boolean.le_of_points fun V hv => ?_)
    rw [← V.mem]
    have hi := (r V).mp hv
    induction n with
    | zero =>
      obtain ⟨z,hz,h⟩ := hi.1
      exact (V.extensional.eq_of_empty_l hz (Viewer.empty_check V)) ▸ h
    | succ n ih =>
      obtain ⟨z,hz,h⟩ := hi.2 _ ih
      have e := V.extensional.eq_of_same_members z (V.proj (checkSucc (checkNat n)))
        fun a => (hz a).trans ((Viewer.check_succ V _ a).symm)
      rw [checkNat, ← e]
      exact h

theorem checkNat_separated (B : Type u) [CompleteBooleanAlgebra B] :
    SeparatedNames (checkNat : ℕ → Name B) :=
  fun V => V.check_injective

end InfinitaryCombinatorics.Formalizations.UniversalNull.ConcreteForest.RandomColumn
