import InfinitaryCombinatorics.Invariants.CountableSplitting
import InfinitaryCombinatorics.MAD.FinIntersectionLower
import InfinitaryCombinatorics.Invariants.Slaloms
import InfinitaryCombinatorics.Invariants.Category

/-! Prediction and evasion on Baire space, with an infinite domain of
prediction. See arXiv:1706.07987, Definitions 2.1 and 2.2. A table is
total for convenience, but entries off its domain never matter. -/
namespace InfinitaryCombinatorics.Invariants
open Set Cardinal Relational SetIdeal Cichon

abbrev Predictor := {D : Set ℕ // D.Infinite} × (∀ n : ℕ, (Fin n → ℕ) → ℕ)

def Predicts (x : ℕ → ℕ) (p : Predictor) : Prop :=
  ∃ k, ∀ n ≥ k, n ∈ p.1.val → p.2 n (fun i => x i) = x n

noncomputable def evasionNumber := bounding Predicts
noncomputable def predictionNumber := dominating Predicts

namespace Prediction

theorem predicts_iff {x : ℕ → ℕ} {p : Predictor} :
    Predicts x p ↔ {n ∈ p.1.val | p.2 n (fun i => x i) ≠ x n}.Finite := by
  constructor
  · rintro ⟨k,h⟩
    exact (finite_lt_nat k).subset fun n hn => lt_of_not_ge fun l => hn.2 (h n l hn.1)
  intro h
  obtain ⟨m,hm⟩ := h.bddAbove
  exact ⟨m+1,fun n l hn => Classical.byContradiction fun ne =>
    (not_le_of_gt l) (hm (show n ∈ {n ∈ p.1.val | p.2 n (fun i => x i) ≠ x n}
      from ⟨hn,ne⟩))⟩

theorem dominates : Dominates Predicts univ :=
  fun x => ⟨(⟨univ,infinite_univ⟩,fun n _ => x n),mem_univ _,0,fun _ _ _ => rfl⟩

def bits (x : Real₂) (n : ℕ) : ℕ := (x n).toNat

theorem meagre (p : Predictor) : category.Small (· ∈ {x | Predicts (bits x) p}) := by
  let U (k : ℕ) := {x : Real₂ | ∃ n ≥ k, n ∈ p.1.val ∧
    p.2 n (fun i => bits x i) ≠ bits x n}
  have op (k) : IsOpen (U k) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨n,nk,hn,ne⟩
    refine ⟨PiNat.cylinder x (n+1),?_,PiNat.isOpen_cylinder _ _ _,PiNat.self_mem_cylinder _ _⟩
    intro y hy
    have eq : (fun i : Fin n => bits y i) = fun i : Fin n => bits x i :=
      funext fun (i : Fin n) => congrArg Bool.toNat (hy _ (Nat.lt_succ_of_lt i.isLt))
    exact ⟨n,nk,hn,by rw [eq,show bits y n = bits x n from
      congrArg Bool.toNat (hy n (Nat.lt_succ_self _))]; exact ne⟩
  have dense (k) : Dense (U k) := by
    apply dense_iff_inter_open.mpr
    rintro s hs ⟨x,hx⟩
    obtain ⟨m,hm⟩ := cylinder_inside hs hx
    obtain ⟨n,hn,l⟩ := infinite_exists_gt p.1.property (max m k)
    let a := p.2 n (fun i => bits x i)
    let y : Real₂ := fun i => if i < n then x i else decide (a = 0)
    have same (i) (hi : i < n) : y i = x i := if_pos hi
    refine ⟨y,hm (fun i h => same i (h.trans_le ((le_max_left _ _).trans l.le))),
      n,(le_max_right _ _).trans l.le,hn,?_⟩
    have eq : (fun i : Fin n => bits y i) = fun i : Fin n => bits x i :=
      funext fun i => congrArg Bool.toNat (same i i.isLt)
    rw [eq]
    change a ≠ (y n).toNat
    by_cases h : a = 0 <;> simp [y,h]
  have small (k) : IsMeagre (U k)ᶜ :=
    IsNowhereDense.isMeagre
      (isClosed_isNowhereDense_iff_compl.mpr (by rw [compl_compl]; exact ⟨op k,dense k⟩)).2
  apply IsMeagre.mono _ (isMeagre_iUnion small)
  rintro x ⟨k,h⟩
  exact mem_iUnion.mpr ⟨k,fun ⟨n,l,hn,ne⟩ => ne (h n l hn)⟩

theorem category_le : GT (membership category) Predicts :=
  ⟨bits,fun p => ⟨_,meagre p⟩,fun _ _ => id⟩

theorem unbounded : Relational.Unbounded Predicts univ := by
  rintro ⟨p,h⟩
  exact category_admissible.1 (category.subset_small (meagre p)
    (fun x _ => h _ (mem_univ (bits x))))

end Prediction

end InfinitaryCombinatorics.Invariants
