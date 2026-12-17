import InfinitaryCombinatorics.Forcing.Boolean.Reading
import YesMetaZFC.SetTheory.Ord.Natural
import YesMetaZFC.Tactic.Witness.Standard

/-! The full internal omega. Induction on the external numerals is performed
on the Boolean region where the comparison set is inductive. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

def succName (x : Name B) : Name B :=
  .mk (Option x.idx) (fun i => i.elim x x.child) (fun i => i.elim ⊤ x.weight)

def num : ℕ → Name B
  | 0 => family (fun i : Empty => i.elim)
  | n+1 => succName (num n)

def naturals : Name B := family num

namespace Point
variable (U : Point B)

theorem empty_num (x : U.model.Domain) : ¬ U.model.mem x (U.proj (num 0)) := by
  obtain ⟨a,rfl⟩ := U.onto x
  rw [U.mem, num, mem_family]
  simp

theorem succ_name (x : Name B) : U.model.SuccessorOf (U.proj (succName x)) (U.proj x) := by
  intro y
  obtain ⟨a,rfl⟩ := U.onto y
  have e : Name.mem a (succName x) = Name.mem a x ⊔ Name.eqv a x := by
    refine le_antisymm (iSup_le fun i => ?_) (sup_le (iSup_le fun i => ?_) ?_)
    · cases i with
      | none => exact inf_le_right.trans le_sup_right
      | some i => exact (le_iSup (fun j => x.weight j ⊓ Name.eqv a (x.child j)) i).trans le_sup_left
    · exact le_iSup_of_le (some i) le_rfl
    · exact le_iSup_of_le none (le_inf le_top le_rfl)
  rw [U.mem, e, U.sup, ← U.mem, ← U.eq]
  exact or_congr Iff.rfl ⟨fun h => h ▸ (fun _ => Iff.rfl), U.extensional.eq_of_same_members _ _⟩

theorem lt_num {m n : ℕ} (h : m < n) : U.model.mem (U.proj (num m)) (U.proj (num n)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [num, U.succ_name]
    rcases (Nat.lt_succ_iff.mp h).eq_or_lt with h|h
    · subst n
      exact Or.inr fun _ => Iff.rfl
    · exact Or.inl (ih h)

theorem num_injective : Function.Injective (fun n => U.proj (num n)) := by
  intro m n h
  have irr := KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l U.models_zfc))
  change U.proj (num m) = U.proj (num n) at h
  rcases lt_trichotomy m n with l|l|l
  · have k := U.lt_num l
    rw [h] at k
    exact (irr _ k).elim
  · exact l
  · have k := U.lt_num l
    rw [h] at k
    exact (irr _ k).elim

theorem mem_num (m n : ℕ) : U.model.mem (U.proj (num m)) (U.proj (num n)) ↔ m < n := by
  refine ⟨fun h => ?_, U.lt_num⟩
  induction n with
  | zero => exact (U.empty_num _ h).elim
  | succ n ih =>
    rw [num, U.succ_name] at h
    rcases h with h|h
    · exact Nat.lt_succ_of_lt (ih h)
    · exact Nat.lt_succ_iff.mpr (U.num_injective (U.extensional.eq_of_same_members _ _ h)).le

theorem num_mem (n : ℕ) : U.model.mem (U.proj (num n)) (U.proj naturals) :=
  U.in_family num n

theorem omega_name : U.model.IsOmega (U.proj naturals) := by
  constructor
  · refine ⟨⟨_, U.empty_num, U.num_mem 0⟩, ?_⟩
    have h := Reads.allOf (B := B) num (p := fun x => Name.mem (succName x) naturals)
      (R := fun V x => ∃ y, V.model.SuccessorOf y x ∧ V.model.mem y (V.proj naturals)) (by
        intro x V
        rw [← V.mem]
        refine ⟨fun h => ⟨_, V.succ_name x, h⟩, ?_⟩
        rintro ⟨y,hy,h⟩
        have e := V.extensional.eq_of_same_members y (V.proj (succName x))
          fun z => (hy z).trans ((V.succ_name x z).symm)
        exact e ▸ h)
    apply (h U).mp
    refine U.mono U.top (le_iInf fun n => le_of_points fun V _ => ?_)
    exact (V.mem _ _).mp (V.num_mem (n+1))
  · intro y
    obtain ⟨t,rfl⟩ := U.onto y
    let ρ : Assignment B 1 := ⟨fun _ => t, fun _ => t⟩
    have r : Reads (value ρ (Formula.isInductive (.bound 0)))
        (fun V => V.model.IsInductive (V.proj t)) := by
      intro V
      dsimp only
      rw [← V.truth, Formula.satisfies_isInductive_iff]
      rfl
    intro ht
    apply (Reads.allOf num (p := fun x => Name.mem x t)
      (R := fun V x => V.model.mem x (V.proj t)) (fun x => Reads.mem x t) U).mp
    refine U.mono ((r U).mpr ht) (le_iInf fun n => le_of_points fun V hv => ?_)
    rw [← V.mem]
    have hi := (r V).mp hv
    induction n with
    | zero =>
      obtain ⟨z,hz,h⟩ := hi.1
      exact (V.extensional.eq_of_empty_l hz V.empty_num) ▸ h
    | succ n ih =>
      obtain ⟨z,hz,h⟩ := hi.2 _ ih
      have e := V.extensional.eq_of_same_members z (V.proj (succName (num n)))
        fun a => (hz a).trans ((V.succ_name _ a).symm)
      rw [num, ← e]
      exact h

end Point
end InfinitaryCombinatorics.Forcing.Boolean
