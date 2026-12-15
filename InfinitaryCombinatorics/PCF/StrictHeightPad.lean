import InfinitaryCombinatorics.PCF.SingleGraphLimit

/-!
# Interpolating sparse prescribed heights

Fix a cofinal set of allowed heights at each natural rank. Build a
strict interpolation table before choosing the sparse prescriptions.
Only a rank-dependent lower bound and a gap to the next prescribed
rank will be needed.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

/-- A diagonal barrier, uniform in all later sparse prescriptions. -/
theorem strict_height_barrier (H : ℕ → Set ℕ) (hh : ∀ i, IsCofinal (H i)) :
    ∃ b : ℕ → ℕ, (∀ i, i < b i) ∧
      ∀ s v : ℕ → ℕ, (∀ i, v i ∈ H (s i)) → (∀ i, b (s i) ≤ v i) →
        (∀ i, v i < s (i+1)) →
        ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ i, g i ∈ H i) ∧ (∀ i, g (s i) = v i) := by
  classical
  choose w hw hl using fun i t : ℕ => hh i (t+1)
  let p (n : ℕ) : ℕ → ℕ := Nat.rec (w 0 n) (fun i a => w (i+1) a)
  have hp (n) : StrictMono (p n) :=
    strictMono_nat_of_lt_succ fun i => hl (i+1) (p n i)
  have hmem (n i) : p n i ∈ H i := by
    cases i with
    | zero => exact hw 0 n
    | succ i => exact hw _ _
  have hgt (n i) : n < p n i :=
    lt_of_lt_of_le (show n < p n 0 from hl 0 n) ((hp n).monotone (Nat.zero_le i))
  refine ⟨fun n => p n n,fun n => hgt n n,fun s v hv hle hgap => ?_⟩
  have hs (i) : s i < v i := lt_of_lt_of_le (hgt (s i) (s i)) (hle i)
  have hmono : StrictMono s := strictMono_nat_of_lt_succ fun i => (hs i).trans (hgap i)
  have hex (j : ℕ) : ∃ i, j ≤ s i := ⟨j,hmono.id_le j⟩
  let r (j : ℕ) := Nat.find (hex j)
  have hr (j) : j ≤ s (r j) := Nat.find_spec (hex j)
  have hmin {j i} (h : j ≤ s i) : r j ≤ i := Nat.find_min' (hex j) h
  have hfix (i) : r (s i) = i := le_antisymm (hmin le_rfl) (hmono.le_iff_le.mp (hr (s i)))
  let g (j : ℕ) := if j = s (r j) then v (r j) else p (s (r j)) j
  have bound (j) : p (s (r j)) j ≤ g j := by
    unfold g
    split
    · next he => simpa only [← he] using (hle (r j))
    exact le_rfl
  refine ⟨g,strictMono_nat_of_lt_succ fun j => ?_,fun j => ?_,fun i => ?_⟩
  · by_cases he : j = s (r j)
    · have hnext : r j + 1 ≤ r (j+1) := Nat.succ_le_of_lt
        (hmono.lt_iff_lt.mp (lt_of_eq_of_lt he.symm (hr (j+1))))
      have h := lt_of_lt_of_le (hgap (r j)) (hmono.monotone hnext)
      have h' := h.trans (hgt _ (j+1))
      exact lt_of_eq_of_lt (if_pos he : g j = v (r j)) (h'.trans_le (bound (j+1)))
    have hr' : r (j+1) = r j := le_antisymm
      (hmin (Nat.succ_le_of_lt ((hr j).lt_of_ne he)))
      (hmin ((Nat.le_succ j).trans (hr (j+1))))
    have h := bound (j+1)
    rw [hr'] at h
    exact lt_of_eq_of_lt (if_neg he : g j = p (s (r j)) j)
      (((hp _ ) (Nat.lt_succ_self j)).trans_le h)
  · unfold g
    split
    · next he => simpa only [← he] using hv (r j)
    exact hmem _ _
  unfold g
  rw [hfix i,if_pos rfl]

end InfinitaryCombinatorics.PCF
