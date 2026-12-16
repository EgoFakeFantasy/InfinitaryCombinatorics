import InfinitaryCombinatorics.PCF.SplitLowOrShift
import InfinitaryCombinatorics.PCF.RecurrentMargins

/-!
# One actual terminal and positive-row schedule on the whole chosen stationary set
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}
  {α : Point τ} {z : Section D} {g' : Point δ → Ordinal.{u}} {r l : ℕ}

noncomputable def sourceSchedule (k : Point δ → Cardinal.{u}) (a : ℕ) (j : Point δ) (n : ℕ) :
    Cardinal.{u} := horizontalRow k (aboveSlot a n j) j

theorem SimultaneousFirstBlock.label_size
    (p : SimultaneousFirstBlock k μ S i t a R e c b)
    (h : CutRowData k μ G C) (n : ℕ) : (c n).IsRegular ∧ δ < c n := by
  refine ⟨true_length_regular (fun j => rowArray_regular h.aleph (j,aboveSlot a n j))
    (Ideal.finiteSet_isProper.pushforward _) (p.actual n),?_⟩
  refine (h.large i).trans ((lt_omegaStep _).trans ?_)
  cases n with
  | zero => exact (lt_omegaStep _).trans p.higher
  | succ n => exact (lt_finStep_succ _ _).trans_le (p.late n).1

theorem slot_margin_input (hd : δ.IsRegular) (h : CutRowData k μ G C)
    (ht : ∀ j ∈ T, ∃ t e c b, horizontalRow k 0 t < μ ∧
      SimultaneousFirstBlock k μ S j t a R e c b) :
    ∃ x B, MarginInput T (sourceSchedule k a) B x ∧
      ∀ j ∈ T, ∃ t b, horizontalRow k 0 t < μ ∧
        SimultaneousFirstBlock k μ S j t a R (x j) (B j) b := by
  classical
  letI := point_nonempty hd
  choose! t x c b hp using ht
  let B (j : Point δ) := if j ∈ T then c j else sourceSchedule k a j
  have hb (j) (hj : j ∈ T) : B j = c j := if_pos hj
  have hf (j n) : (sourceSchedule k a j n).IsRegular ∧ δ < sourceSchedule k a j n :=
    ⟨rowArray_regular h.aleph (j,aboveSlot a n j),
      (h.large j).trans (base_lt_horizontalRow _ _ _)⟩
  refine ⟨x,B,⟨hf,?_,fun i hi m => ((hp i hi).2.sites m).2,
    fun i hi => (hp i hi).2.finalSeg,?_⟩,?_⟩
  · intro j n
    by_cases hj : j ∈ T
    · rw [hb j hj]
      exact (hp j hj).2.label_size h n
    simpa only [B,if_neg hj] using hf j n
  · intro i hi K hk he n
    rw [hb i hi]
    exact (hp i hi).2.stable K hk he n
  intro j hj
  rw [hb j hj]
  exact ⟨t j,b j,hp j hj⟩

end InfinitaryCombinatorics.PCF
