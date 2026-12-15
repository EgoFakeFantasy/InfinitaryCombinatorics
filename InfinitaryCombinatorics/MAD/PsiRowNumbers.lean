import InfinitaryCombinatorics.MAD.PsiFiniteRows

/-!
# The two finite-row numbers

Tsaban, Propositions 1.8 and 2.3, upper bounds and exact values.
Use the same countable support throughout a table, not merely
coordinatewise countable sets varying with n.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace.Stars

open Set Cardinal Invariants PCF Filter

variable {X : Type} [Infinite X] {d : Test}

theorem table_family (d : Test) (X : Type) [Infinite X] :
    ∃ F : Set (Table X), TableFamily d F ∧ #F ≤ max (threshold d) (supportCof X) := by
  obtain ⟨R,size,sm,cover⟩ := (supportCof_iff (X := X)).mp le_rfl
  choose r hr using fun C : R => sweep (sm _ C.property)
  obtain ⟨D,hD,sd⟩ := counter_family d
  let p (x : D × R) (n : ℕ) := r x.2 (x.1.val n)
  refine ⟨range p,?_,mk_range_le.trans ?_⟩
  · intro g
    obtain ⟨C,cm,inc⟩ := cover _ (support_countable g)
    let c : R := ⟨C,cm⟩
    have step (n : ℕ) : ∃ N, ∀ k ≥ N, g n ⊆ r c k := by
      have event : ∀ᶠ k in atTop, ∀ x ∈ (g n : Set X), x ∈ r c k := by
        apply (g n).finite_toSet.eventually_all.mpr
        intro x hx
        exact eventually_atTop.mpr (hr c x (inc (mem_iUnion.mpr ⟨n,hx⟩)))
      obtain ⟨N,hN⟩ := eventually_atTop.mp event
      exact ⟨N,fun k l _ m => hN k l _ m⟩
    choose t ht using step
    obtain ⟨f,m,b⟩ := hD t
    exact ⟨_,mem_range_self ((⟨f,m⟩ : D),c),b.mono fun n hn => ht n _ hn⟩
  · rw [mk_prod,lift_id,lift_id]
    exact (mul_le_mul' (sd.trans (le_max_left _ _)) (size.trans (le_max_right _ _))).trans_eq
      (mul_eq_self ((threshold_bounds d).1.le.trans (le_max_left _ _)))

theorem table_number (d : Test) (X : Type) [Infinite X] :
    minimumSize (TableFamily (X := X) d) = max (threshold d) (supportCof X) := by
  obtain ⟨F,hf,m⟩ := table_family d X
  refine le_antisymm ((minimumSize_le hf).trans m) ?_
  obtain ⟨B,hB,e⟩ := minimumSize_attained (P := TableFamily (X := X) d) ⟨F,hf⟩
  exact (max_le hB.scale_bound hB.support_bound).trans_eq e

theorem table_cof (X : Type) [Infinite X] :
    Order.cof (Table X) = max dominatingNumber (supportCof X) := by
  have e : Order.cof (Table X) = minimumSize (TableFamily (X := X) .menger) := by
    obtain ⟨F,hf,le⟩ := table_family .menger X
    obtain ⟨B,hB,sb⟩ := minimumSize_attained (P := TableFamily (X := X) .menger) ⟨F,hf⟩
    obtain ⟨S,hS,ss⟩ := Order.exists_cof_eq (Table X)
    exact le_antisymm ((Order.cof_le (show IsCofinal B from hB)).trans_eq sb)
      ((minimumSize_le (show TableFamily .menger S from hS)).trans_eq ss)
  exact e.trans (table_number .menger X)

theorem table_often (X : Type) [Infinite X] :
    minimumSize (fun F : Set (Table X) => ∀ g : Table X,
      ∃ f ∈ F, ∀ N, ∃ n ≥ N, g n ⊆ f n) = max boundingNumber (supportCof X) :=
  table_number .hurewicz X

end InfinitaryCombinatorics.TBE.PsiSpace.Stars
