import Formalizations.MeetingMADArithmetic.Derivative

namespace Formalizations.MeetingMADArithmetic

open Set
open scoped BigOperators
open Formalizations.MeetingMAD

/-- AP dimension is length minus one. Dimension zero records a singleton. -/
def AP (d : ℕ) (A : Set ℤ) : Prop :=
  ∃ b t : ℤ, 0 < t ∧ ∀ i : ℕ, i ≤ d → b + (i : ℤ)*t ∈ A

/-- Finite-sums dimension is the number of distinct positive generators
minus one; the empty sum is not required. -/
def Folkman (d : ℕ) (A : Set ℤ) : Prop :=
  ∃ u : Fin (d+1) → ℤ, Function.Injective u ∧ (∀ i, 0 < u i) ∧
    ∀ S : Finset (Fin (d+1)), S.Nonempty → ∑ i ∈ S, u i ∈ A

theorem ap_cube {d : ℕ} {A : Set ℤ} (h : AP d A) : Cube d A := by
  obtain ⟨b,t,ht,h⟩ := h
  refine ⟨b,fun _ => t, fun _ => ht,fun S => ?_⟩
  have hs : S.card ≤ d := by
    have hx := Finset.card_le_univ S
    simpa using hx
  simpa [Finset.sum_const, nsmul_eq_mul] using h S.card hs

theorem folkman_cube {d : ℕ} {A : Set ℤ} (h : Folkman d A) : Cube d A := by
  obtain ⟨u,hi,hu,hs⟩ := h
  let e : Fin d ↪ Fin (d+1) := ⟨Fin.castSucc, Fin.castSucc_injective _⟩
  refine ⟨u (Fin.last d),fun i => u (e i),fun i => hu (e i),fun S => ?_⟩
  have hn : Fin.last d ∉ S.map e := by
    intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp h
    have hval := congrArg Fin.val he
    change i.val = d at hval
    omega
  have hp := hs (insert (Fin.last d) (S.map e)) (Finset.insert_nonempty _ _)
  rw [Finset.sum_insert hn, Finset.sum_map] at hp
  exact hp

/-- Rank definitions use exactly the same finite carrier as the cube rank;
the cardinal range is justified by the embeddings above. -/
noncomputable def apRank (D : Finset ℤ) (A : Set ℤ) : ℕ := by
  classical
  exact ((Finset.range (D.card+1)).filter (fun d => AP d (A ∩ ↑D))).sup id

noncomputable def folkmanRank (D : Finset ℤ) (A : Set ℤ) : ℕ := by
  classical
  exact ((Finset.range (D.card+1)).filter (fun d => Folkman d (A ∩ ↑D))).sup id

theorem apRank_le_cubeRank (D : Finset ℤ) (A : Set ℤ) :
    apRank D A ≤ cubeRank D A := by
  classical
  unfold apRank cubeRank
  apply Finset.sup_mono
  intro d hd
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,ap_cube (Finset.mem_filter.mp hd).2⟩

theorem folkmanRank_le_cubeRank (D : Finset ℤ) (A : Set ℤ) :
    folkmanRank D A ≤ cubeRank D A := by
  classical
  unfold folkmanRank cubeRank
  apply Finset.sup_mono
  intro d hd
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,folkman_cube (Finset.mem_filter.mp hd).2⟩

theorem ap_mono {d : ℕ} {A B : Set ℤ} (h : A ⊆ B) : AP d A → AP d B := by
  rintro ⟨b,t,ht,hp⟩
  exact ⟨b,t,ht,fun i hi => h (hp i hi)⟩

theorem folkman_mono {d : ℕ} {A B : Set ℤ} (h : A ⊆ B) : Folkman d A → Folkman d B := by
  rintro ⟨u,hi,hu,hp⟩
  exact ⟨u,hi,hu,fun S hs => h (hp S hs)⟩

theorem apRank_mono (D : Finset ℤ) : Monotone (apRank D) := by
  classical
  intro A B hab
  unfold apRank
  apply Finset.sup_mono
  intro d hd
  have h : A ∩ (↑D : Set ℤ) ⊆ B ∩ (↑D : Set ℤ) := fun _ hx => ⟨hab hx.1,hx.2⟩
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,ap_mono h (Finset.mem_filter.mp hd).2⟩

theorem folkmanRank_mono (D : Finset ℤ) : Monotone (folkmanRank D) := by
  classical
  intro A B hab
  unfold folkmanRank
  apply Finset.sup_mono
  intro d hd
  have h : A ∩ (↑D : Set ℤ) ⊆ B ∩ (↑D : Set ℤ) := fun _ hx => ⟨hab hx.1,hx.2⟩
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,folkman_mono h (Finset.mem_filter.mp hd).2⟩

/-- All ranks dominated by the cube rank inherit literal empty derivative
survival with the same cap sequence. -/
theorem dominated_empty_derivative (D : Finset ℤ) (r : Set ℤ → ℕ)
    (hr : ∀ A, r A ≤ cubeRank D A) (j : ℕ) :
    derivative (↑D : Set ℤ) r cap j ∅ = ∅ := by
  have h := derivative_domain_mono (D := (↑D : Set ℤ)) (E := (↑D : Set ℤ))
    (Subset.rfl) (rank := r) (s := cubeRank D)
    (fun A B hab => (hr A).trans (cubeRank_mono D hab))
    (cap := cap) j (A := ∅) (B := ∅) (Subset.rfl)
  rw [derivative_empty] at h
  exact Set.subset_empty_iff.mp h

theorem dominated_empty_survives (D : ℕ → Finset ℤ) (r : ℕ → Set ℤ → ℕ)
    (hr : ∀ n A, r n A ≤ cubeRank (D n) A) :
    EmptySurvives (fun n => (↑(D n) : Set ℤ)) r cap := by
  intro j
  refine ⟨0,fun n hn => ?_⟩
  change r n (derivative (↑(D n) : Set ℤ) (r n) cap j ∅) ≤ cap j
  rw [dominated_empty_derivative _ _ (hr n)]
  exact le_trans (hr n _) (by rw [cubeRank_empty]; exact Nat.zero_le _)

theorem ap_empty_survives (D : ℕ → Finset ℤ) :
    EmptySurvives (fun n => (↑(D n) : Set ℤ)) (fun n => apRank (D n)) cap :=
  dominated_empty_survives D _ (fun n => apRank_le_cubeRank (D n))

theorem folkman_empty_survives (D : ℕ → Finset ℤ) :
    EmptySurvives (fun n => (↑(D n) : Set ℤ)) (fun n => folkmanRank (D n)) cap :=
  dominated_empty_survives D _ (fun n => folkmanRank_le_cubeRank (D n))

end Formalizations.MeetingMADArithmetic

