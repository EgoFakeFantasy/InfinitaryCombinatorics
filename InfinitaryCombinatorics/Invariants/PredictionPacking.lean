import InfinitaryCombinatorics.Invariants.Prediction

/-! A finite list branches at only finitely many first differences.
Encode long prefixes into a slalom and predict at a nonbranching
position in each window. No monotonicity is required of the width. -/
namespace InfinitaryCombinatorics.Invariants.Prediction
open Set Cardinal Relational SetIdeal Cichon Localization

private theorem branch (x y : ℕ → ℕ) :
    ∃ k, ∀ n, (∀ i < n, x i = y i) → x n ≠ y n → k = n := by
  by_cases h : ∃ n, x n ≠ y n
  · exact ⟨Nat.find h,fun n p ne => le_antisymm (Nat.find_min' h ne)
      (le_of_not_gt fun lt => Nat.find_spec h (p _ lt))⟩
  exact ⟨0,fun n _ ne => False.elim (h ⟨n,ne⟩)⟩

private theorem window (S : Finset ℕ) (x : ℕ → ℕ → ℕ) (m h : ℕ) (size : S.card ≤ h) :
    ∃ n ≥ m, n ≤ m + h*h ∧ ∃ f : (Fin n → ℕ) → ℕ,
      ∀ a ∈ S, f (fun i => x a i) = x a n := by
  classical
  choose bad hb using fun t : ℕ × ℕ => branch (x t.1) (x t.2)
  let B := (S ×ˢ S).image bad
  have small : B.card ≤ h*h :=
    Finset.card_image_le.trans (by rw [Finset.card_product]; exact Nat.mul_le_mul size size)
  obtain ⟨n,mem,out⟩ : ∃ n ∈ Finset.Icc m (m+h*h), n ∉ B := by
    by_contra! sub
    have le := (Finset.card_le_card (show Finset.Icc m (m+h*h) ⊆ B from
      fun _ hn => sub _ hn)).trans small
    rw [Nat.card_Icc] at le
    omega
  obtain ⟨l,u⟩ := Finset.mem_Icc.mp mem
  have value (s : Fin n → ℕ) : ∃ b, ∀ a ∈ S, (fun i : Fin n => x a i) = s → b = x a n := by
    by_cases ex : ∃ a ∈ S, (fun i : Fin n => x a i) = s
    · obtain ⟨a,ha,rfl⟩ := ex
      refine ⟨x a n,fun c hc eq => ?_⟩
      by_contra ne
      exact out (Finset.mem_image.mpr ⟨(a,c),Finset.mem_product.mpr ⟨ha,hc⟩,
        hb (a,c) n (fun i hi => congrFun eq.symm ⟨i,hi⟩) ne⟩)
    exact ⟨0,fun a ha eq => False.elim (ex ⟨a,ha,eq⟩)⟩
  choose f hf using value
  exact ⟨n,l,u,f,fun a ha => hf _ _ ha rfl⟩

private theorem code_prefix (m : ℕ) : ∃ enc : (ℕ → ℕ) → ℕ, ∃ dec : ℕ → ℕ → ℕ,
    ∀ x i, i < m → dec (enc x) i = x i := by
  classical
  obtain ⟨e,inj⟩ := Countable.exists_injective_nat (Fin m → ℕ)
  let cut (x : ℕ → ℕ) : Fin m → ℕ := fun i => x i
  refine ⟨fun x => e (cut x),fun a i =>
    if h : i < m then Function.invFun e a ⟨i,h⟩ else 0,fun x i h => ?_⟩
  simp only [dif_pos h,Function.leftInverse_invFun inj (cut x)]
  rfl

theorem le_localization (h : ℕ → ℕ) :
    GT Predicts (Catches (b := fun _ => ℕ) (h := h)) := by
  classical
  choose enc dec correct using fun i => code_prefix (i + h i * h i + 1)
  let pack (x : ℕ → ℕ) (i : ℕ) := enc i x
  have build (S : NatSlalom h) : ∃ p, ∀ x, Catches (pack x) S → Predicts x p := by
    choose n lo hi f good using fun i => window (S.val i) (dec i) i (h i) (S.property i)
    have inf : (range n).Infinite := by
      intro fin
      obtain ⟨k,hk⟩ := fin.bddAbove
      exact (Nat.not_succ_le_self k) ((lo _).trans (hk (mem_range_self (k+1))))
    let table (j : ℕ) (s : Fin j → ℕ) :=
      if e : j ∈ range n then
        f e.choose (fun a => s ⟨a.val,a.isLt.trans_le e.choose_spec.le⟩)
      else 0
    refine ⟨(⟨_,inf⟩,table),?_⟩
    rintro x ⟨k,hk⟩
    refine ⟨(Finset.range k).sup n + 1,fun j hj mem => ?_⟩
    change j ∈ range n at mem
    have ge : k ≤ mem.choose := le_of_not_gt fun lt =>
      (not_le_of_gt hj) (mem.choose_spec ▸ Finset.le_sup (f := n) (Finset.mem_range.mpr lt))
    have u := correct mem.choose x
    have cut : (fun a : Fin (n mem.choose) => dec mem.choose (pack x mem.choose) a) =
        fun a : Fin (n mem.choose) => x a :=
      funext fun a => u _ (Nat.lt_succ_of_le (a.isLt.le.trans (hi _)))
    have g := good mem.choose _ (hk _ ge)
    rw [cut] at g
    change table j (fun i => x i) = x j
    unfold table
    rw [dif_pos mem]
    exact g.trans ((u _ (Nat.lt_succ_of_le (hi _))).trans (congrArg x mem.choose_spec))
  choose p hp using build
  exact ⟨pack,p,fun x S => hp S x⟩

theorem le_null_inclusion : GT Predicts (inclusion nullIdeal) := by
  obtain ⟨h,gt⟩ := localization_le_null
  exact (le_localization h).trans gt

end InfinitaryCombinatorics.Invariants.Prediction
