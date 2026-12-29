import InfinitaryCombinatorics.Filters.RowPower

/-!
# Reductions for row powers

The maximum of the two coordinates agrees with the second coordinate
outside a finite initial segment of each row. It has finite fibers, and
its restriction to row zero recovers the original set exactly.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set

theorem rowPower_rb (e : ℕ ≃ ℕ × ℕ) {J : SetIdeal ℕ} (h : Admissible J) :
    RudinBlass J (rowPower e J) := by
  let f (k : ℕ) := max (e k).1 (e k).2
  have eval (i j : ℕ) : f (e.symm (i,j)) = max i j := by simp [f]
  have fin : FiniteToOne f := by
    apply (finiteToOne_iff _).mpr
    intro n
    apply (((finite_Iic n).prod (finite_Iic n)).preimage e.injective.injOn).subset
    intro k hk
    have eq : max (e k).1 (e k).2 = n := hk
    exact ⟨(le_max_left _ _).trans_eq eq,(le_max_right _ _).trans_eq eq⟩
  refine ⟨f,fin,PcfProject.Ideal.ext fun p => ?_⟩
  refine Iff.trans (rowPower_small e J {k | p (f k)}) ?_
  change (∀ i : ℕ, J.Small (fun j => p (f (e.symm (i,j))))) ↔ J.Small p
  simp only [eval]
  constructor
  · intro hs
    simpa only [max_eq_right (Nat.zero_le _)] using hs 0
  · intro hs i
    apply J.subset_small (J.union_small (h.finite_small (finite_lt_nat i)) hs)
    intro j hj
    rcases lt_or_ge j i with lt|le
    · exact Or.inl lt
    · exact Or.inr (by rwa [max_eq_right le] at hj)

theorem rowPower_kb (e : ℕ ≃ ℕ × ℕ) (J : SetIdeal ℕ) :
    KatetovBlass (rowPower e J) J := by
  let f (j : ℕ) := e.symm (0,j)
  have inj : Function.Injective f := fun _ _ h => (Prod.mk.inj (e.symm.injective h)).2
  exact ⟨f,fun _ hs => hs.preimage inj.injOn,fun s hs => (rowPower_small e J s).mp hs 0⟩

variable (e d : ℕ ≃ ℕ × ℕ) {J K : SetIdeal ℕ}

theorem rowPower_katetov_iff (hJ : Admissible J) (hK : Admissible K) :
    Katetov (rowPower e J) (rowPower d K) ↔ Katetov J K :=
  ⟨fun h => (rowPower_rb e hJ).kb.katetov.trans (h.trans (rowPower_kb d K).katetov),
   fun h => (rowPower_kb e J).katetov.trans (h.trans (rowPower_rb d hK).kb.katetov)⟩

theorem rowPower_katetovBlass_iff (hJ : Admissible J) (hK : Admissible K) :
    KatetovBlass (rowPower e J) (rowPower d K) ↔ KatetovBlass J K :=
  ⟨fun h => (rowPower_rb e hJ).kb.trans (h.trans (rowPower_kb d K)),
   fun h => (rowPower_kb e J).trans (h.trans (rowPower_rb d hK).kb)⟩

end InfinitaryCombinatorics.SetIdeal
