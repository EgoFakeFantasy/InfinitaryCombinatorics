import InfinitaryCombinatorics.MAD.KatetovDiagonal

/-! Guzmán's no-top corollary under 𝔰 ≤ 𝔟, JSL, DOI 10.1017/jsl.2023.25,
Corollary 28. Bookkeeping accepts an indexed list of targets since the
same proof only counts pairs of a target and a map. There is no claim
about the nonexistence of maximal (as opposed to greatest) MAD ideals. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants SetIdeal

/-- Diagonalize against a prescribed list of MAD ideals, retaining the
seed and the entire positive-sequence conclusion. -/
theorem avoid_katetov_targets {ι : Type} {D : Set (Set ℕ)}
    (hsb : R0.splittingNumber ≤ boundingNumber)
    (ha : R0.AlmostDisjoint D) (hc : D.Countable)
    (B : ι → Set (Set ℕ)) (ht : #ι ≤ 𝔠) (hb : ∀ i, MAD (B i)) :
    ∃ A, D ⊆ A ∧ WeaklyTight A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 ∧
      (∀ s, WeakTower.Meets s A) ∧ ∀ i, ¬ Katetov (generatedIdeal A) (generatedIdeal (B i)) := by
  obtain ⟨X,hx,hy⟩ := joint_splitters
  let T := (ℕ → Set ℕ) ⊕ (ι × (ℕ → ℕ))
  have hT : #T ≤ 𝔠 := by
    have hf : #(ℕ → ℕ) = 𝔠 := by
      simp only [mk_arrow,lift_id,mk_nat,aleph0_power_aleph0]
    have hs : #(ℕ → Set ℕ) = 𝔠 := by
      simp only [mk_arrow,lift_id,mk_set,mk_nat,two_power_aleph0,continuum_power_aleph0]
    simp only [T,mk_sum,mk_prod,lift_id,hf,hs,add_eq_max aleph0_le_continuum]
    exact max_le le_rfl ((mul_le_mul_left ht _).trans_eq
      ((mul_eq_max aleph0_le_continuum aleph0_le_continuum).trans (max_self _)))
  let P : T → Set (Set ℕ) → Prop := Sum.elim WeakTower.Meets
    (fun q => WeakTower.Blocked (B q.1) q.2)
  haveI : Nonempty T := ⟨Sum.inl (fun _ => ∅)⟩
  have step : ∀ t (M : Set (WeakTower.Batch X)), WeakTower.Stage D M →
      ∃ p, WeakTower.Extends D M p ∧ ∀ A, WeakTower.family D (insert p M) ⊆ A → P t A := by
    rintro (s | ⟨i,f⟩) M st
    · exact WeakTower.solve st hx hy hsb s
    · exact WeakTower.block st hx hy hsb (hb i) f
  obtain ⟨A,sub,had,hp⟩ := WeakTower.run X hT P ha hc step
  have hm : ∀ s, WeakTower.Meets s A := fun s => hp (Sum.inl s)
  obtain ⟨cs,wt⟩ := WeakTower.meet_all had hm
  refine ⟨A,sub,wt,cs,cs.mad,cs.card,hm,?_⟩
  rintro i ⟨f,hf⟩
  obtain ⟨s,hs,hn⟩ := (show WeakTower.Blocked (B i) f A from hp (Sum.inr (i,f)))
  exact hn (hf s hs)

theorem exists_not_katetov_below (hsb : R0.splittingNumber ≤ boundingNumber)
    {B : Set (Set ℕ)} (hb : MAD B) :
    ∃ A, WeaklyTight A ∧ CompletelySeparable A ∧ MAD A ∧ #A = 𝔠 ∧
      ¬ Katetov (generatedIdeal A) (generatedIdeal B) := by
  obtain ⟨D,ha,hc⟩ := countable_seed
  obtain ⟨A,_,wt,cs,hm,he,_,nd⟩ := avoid_katetov_targets hsb ha hc (fun _ : ℕ => B)
    (mk_nat.trans_le aleph0_le_continuum) (fun _ => hb)
  exact ⟨A,wt,cs,hm,he,nd 0⟩

theorem no_katetov_top_of_s_le_b (hsb : R0.splittingNumber ≤ boundingNumber) :
    ¬ ∃ B : Set (Set ℕ), MAD B ∧
      ∀ A : Set (Set ℕ), MAD A → Katetov (generatedIdeal A) (generatedIdeal B) := by
  rintro ⟨_,hb,top⟩
  obtain ⟨A,_,_,hm,_,hn⟩ := exists_not_katetov_below hsb hb
  exact hn (top A hm)

end InfinitaryCombinatorics.MADTheory
