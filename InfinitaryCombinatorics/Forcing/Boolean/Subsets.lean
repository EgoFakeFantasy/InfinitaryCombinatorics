import InfinitaryCombinatorics.Forcing.Boolean.Naturals
import InfinitaryCombinatorics.Forcing.SplitNames
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! Subsets of omega in the full quotient, including arbitrary mixed names.
A partial infinite name is completed away from its infinitude event. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

def bits (x : Name B) (n : ℕ) := Name.mem (num n) x

def real (v : ℕ → B) : Name B := .mk ℕ num v

theorem bits_real (v : ℕ → B) : bits (real v) = v := by
  funext n
  change (⨆ m, v m ⊓ Name.eqv (num n) (num m)) = v n
  refine le_antisymm (iSup_le fun m => le_of_points fun V h => ?_) (le_iSup_of_le n (by simp))
  rw [V.inf, ← V.eq] at h
  exact (V.num_injective h.2).symm ▸ h.1

theorem Point.real_subset (U : Point B) (v : ℕ → B) :
    U.model.MemberSubset (U.proj (real v)) (U.proj naturals) := by
  intro a
  obtain ⟨x,rfl⟩ := U.onto a
  rw [U.mem, U.mem, naturals, mem_family]
  exact fun h => U.mono h (iSup_mono fun _ => inf_le_right)

/-- `m ≥ k` is interpreted as `m ∉ k` inside omega. -/
theorem read_often {p : Name B → B} {R : (U : Point B) → U.model.Domain → Prop}
    (h : ∀ x, Reads (p x) (fun U => R U (U.proj x))) :
    Reads (infiniteValue (fun n => p (num n))) (fun U =>
      ∀ k, U.model.mem k (U.proj naturals) →
        ∃ m, U.model.mem m (U.proj naturals) ∧ ¬ U.model.mem m k ∧ R U m) := by
  let q (k : Name B) := ⨆ n, (Name.mem (num n) k)ᶜ ⊓ p (num n)
  have e : infiniteValue (fun n => p (num n)) = ⨅ k, q (num k) := by
    refine iInf_congr fun k => iSup_congr fun n => ?_
    by_cases l : k ≤ n
    · have a : Name.mem (num (B := B) n) (num k) = ⊥ := by
        apply bot_unique
        apply le_of_points
        intro V hv
        exact False.elim ((not_lt_of_ge l) ((V.mem_num _ _).mp ((V.mem _ _).mpr hv)))
      simp [a,l]
    · have a : Name.mem (num (B := B) n) (num k) = ⊤ :=
        top_unique (le_of_points fun V _ => (V.mem _ _).mp (V.lt_num (lt_of_not_ge l)))
      simp [a,l]
  rw [e]
  apply Reads.allOf (p := q) (R := fun U k =>
    ∃ m, U.model.mem m (U.proj naturals) ∧ ¬ U.model.mem m k ∧ R U m)
  intro k
  exact Reads.someOf num (p := fun m => (Name.mem m k)ᶜ ⊓ p m)
    (R := fun U m => ¬ U.model.mem m (U.proj k) ∧ R U m)
    fun m => (Reads.mem m k).neg.conj (h m)

section
variable (M : Structure.{1})

set_predicate Large_d / large_m (w x) in M :=
  ⟪∀ k ∈ w, ∃ n ∈ w, ¬ n ∈ k ∧ n ∈ x⟫

set_predicate Cuts_d / cuts_m (w x s) in M :=
  ⟪(∀ k ∈ w, ∃ n ∈ w, ¬ n ∈ k ∧ n ∈ x ∧ n ∈ s) ∧
    (∀ k ∈ w, ∃ n ∈ w, ¬ n ∈ k ∧ n ∈ x ∧ ¬ n ∈ s)⟫

end

theorem large_reads (x : Name B) :
    Reads (infiniteValue (bits x)) (fun U => Large_d U.model (U.proj naturals) (U.proj x)) :=
  read_often (p := fun m => Name.mem m x) (R := fun U m => U.model.mem m (U.proj x))
    fun m => Reads.mem m x

theorem cuts_reads (x s : Name B) :
    Reads (splits (bits x) (bits s))
      (fun U => Cuts_d U.model (U.proj naturals) (U.proj x) (U.proj s)) :=
  (read_often (p := fun m => Name.mem m x ⊓ Name.mem m s)
    (R := fun U m => U.model.mem m (U.proj x) ∧ U.model.mem m (U.proj s))
    (fun m => (Reads.mem m x).conj (Reads.mem m s))).conj
  (read_often (p := fun m => Name.mem m x ⊓ (Name.mem m s)ᶜ)
    (R := fun U m => U.model.mem m (U.proj x) ∧ ¬ U.model.mem m (U.proj s))
    (fun m => (Reads.mem m x).conj (Reads.mem m s).neg))

def completeBits (x : Name B) (n : ℕ) := bits x n ⊔ (infiniteValue (bits x))ᶜ

theorem complete_infinite (x : Name B) : InfiniteName (completeBits x) := by
  intro k
  apply top_unique
  rw [← sup_compl_eq_top (x := infiniteValue (bits x))]
  refine sup_le ((iInf_le _ k).trans (iSup_mono fun n => iSup_mono fun _ => le_sup_left)) ?_
  exact le_iSup_of_le k (le_iSup_of_le le_rfl le_sup_right)

/-- Every internal infinite subset is represented by a globally infinite name
on its entire validity region, simultaneously at all points. -/
theorem Point.complete_eq (U : Point B) (x : Name B)
    (hs : U.model.MemberSubset (U.proj x) (U.proj naturals))
    (hl : Large_d U.model (U.proj naturals) (U.proj x)) :
    U.proj x = U.proj (real (completeBits x)) := by
  let y := real (completeBits x)
  have sub (a b : Name B) (ha : U.model.MemberSubset (U.proj a) (U.proj naturals))
      (h : ∀ n, infiniteValue (bits x) ≤ bits a n ⇨ bits b n) :
      U.model.MemberSubset (U.proj a) (U.proj b) := by
    have r := Reads.allOf num (p := fun m => Name.mem m a ⇨ Name.mem m b)
      (R := fun V m => V.model.mem m (V.proj a) → V.model.mem m (V.proj b))
      (fun m => (Reads.mem m a).imp (Reads.mem m b))
    have all := (r U).mp (U.mono ((large_reads x U).mpr hl) (le_iInf h))
    exact fun m hm => all m (ha m hm) hm
  have f : U.model.MemberSubset (U.proj x) (U.proj y) := sub x y hs (by
    intro n
    rw [show bits y = _ from bits_real (completeBits x)]
    exact le_himp_iff.mpr (inf_le_right.trans le_sup_left))
  have g : U.model.MemberSubset (U.proj y) (U.proj x) := sub y x (U.real_subset _) (by
    intro n
    rw [show bits y = _ from bits_real (completeBits x), completeBits, le_himp_iff,
      inf_sup_left, inf_compl_eq_bot, sup_bot_eq]
    exact inf_le_right)
  exact U.extensional.eq_of_same_members _ _ fun a => ⟨f a,g a⟩

end InfinitaryCombinatorics.Forcing.Boolean
