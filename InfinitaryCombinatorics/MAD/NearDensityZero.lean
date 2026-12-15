import InfinitaryCombinatorics.MAD.BlockSampler
import InfinitaryCombinatorics.MAD.Katetov

/-!
# The near-reduction to density zero

Combining Proposition 69 and Lemma 70 of Brendle–Guzmán–Hrušák–Raghavan,
arXiv:2206.14936. The countable exceptional family is removed **before**
taking the generated ideal. The same subsequence and sampler work for
all remaining generators and their finite modifications.
-/

namespace InfinitaryCombinatorics.MADTheory.BlockDensity
open Set SetIdeal

variable {A : Set (Set ℕ)} {b : ℕ → Finset ℕ}

theorem near_with_grid (ha : ADFamily A) (h : Grid b) :
    ∃ f : ℕ → ℕ, ∃ m : StrictMono f, ∃ E ⊆ A, E.Countable ∧
      KatetovBlass (generatedIdeal (A \ E)) (ideal (b ∘ f) (h.comp m)) ∧
      KatetovBlass (generatedIdeal (A \ E)) densityZero := by
  obtain ⟨f,m,E,s,c,hE⟩ := common_sparse_subsequence ha h
  have kb : KatetovBlass (generatedIdeal (A \ E)) (ideal (b ∘ f) (h.comp m)) := by
    refine ⟨id,fun _ e => e,katetovMap_generated_iff.mpr ⟨?_,hE⟩⟩
    intro n
    exact finite_small (h.comp m) (finite_singleton n)
  exact ⟨f,m,E,s,c,kb,kb.trans (sampler_kb (h.comp m))⟩

/-- Passage from the bad tests in Lemma 67 to an increasing block
sequence and the KB map, without losing the width hypothesis. -/
theorem near_of_failure (ha : MAD A) {u : ℕ → Set ℕ} (h : BlockSeq u)
    (no : NoCapture A u) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ (∀ d, {i | (u (f i)).ncard ≤ d}.Finite) ∧
      ∃ E ⊆ A, E.Countable ∧ KatetovBlass (generatedIdeal (A \ E)) densityZero := by
  let v i := (h.fin i).toFinset
  have eq : (fun i => (v i : Set ℕ)) = u := funext fun i => (h.fin i).coe_toFinset
  have hv : Grid v := by unfold Grid; rw [eq]; exact h
  obtain ⟨f,m,E,s,c,_,kb⟩ := near_with_grid ha.1.2 hv
  exact ⟨f,m,fun d => (no.width ha h d).preimage m.injective.injOn,E,s,c,kb⟩

/-- Successive rows of lengths 1,2,3,... . -/
def cut : ℕ → ℕ
  | 0 => 0
  | i+1 => cut i + (i+1)

def row (i) := Finset.Ico (cut i) (cut (i+1))

theorem cut_inc : StrictMono cut :=
  strictMono_nat_of_lt_succ (fun i => by
    have e : cut (i+1) = cut i + (i+1) := by rw [cut]
    rw [e]; omega)

theorem row_card (i) : (row i).card = i+1 := by
  have e : cut (i+1) = cut i + (i+1) := by rw [cut]
  rw [row,Nat.card_Ico,e]
  omega

theorem row_grid : Grid row := by
  refine ⟨fun i => Finset.finite_toSet _,fun i => Finset.card_pos.mp (by rw [row_card]; omega),?_⟩
  intro i j l x u y v
  exact (Finset.mem_Ico.mp u).2.trans_le
    ((cut_inc.monotone l).trans (Finset.mem_Ico.mp v).1)

/-- Every MAD is nearly Katětov–Blass below the ordinary density-zero ideal. -/
theorem near_density (ha : MAD A) :
    ∃ E ⊆ A, E.Countable ∧ KatetovBlass (generatedIdeal (A \ E)) densityZero := by
  obtain ⟨_,_,E,s,c,_,k⟩ := near_with_grid ha.1.2 row_grid
  exact ⟨E,s,c,k⟩

end InfinitaryCombinatorics.MADTheory.BlockDensity
