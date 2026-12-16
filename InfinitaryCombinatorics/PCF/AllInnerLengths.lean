import InfinitaryCombinatorics.PCF.LawOnSubladder

/-!
# Actual inner lengths of every positive row and of the terminal row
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
  {d' : ℕ → Cardinal.{u}} {L' : ℕ → Point δ → Cardinal.{u}}
  {J : Ideal (Point δ)}

theorem SimultaneousFirstBlock.screen_size
    (p : SimultaneousFirstBlock k μ S i t a R e c b)
    (h : CutRowData k μ G C) (n : ℕ) : (b n).IsRegular ∧ δ < b n := by
  obtain ⟨V,hV,hv⟩ := p.screen.read (n := n) (m := n+1) fun _ => rfl
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hV.strict_limit)
  have hr (j) : (horizontalRow k (n+1) j).IsRegular := rowArray_regular h.aleph (j,n+1)
  exact ⟨true_length_regular hr hV.ultra.1 hv,
    (h.large i).trans (hV.lower h.continuous h.strict hl
      (h.continuous.singular h.strict hl h.uncountable (h.large i)) hr
      (base_lt_horizontalRow k (n+1)) hv)⟩

/-- All choices away from the owner range are immaterial.
The late and early inner readings on that range use the same inner law. -/
theorem OrderedCutSpine.all_lengths (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) :
    ∃ L : ℕ → Point δ → Cardinal.{u},
      (∀ n j, (L n j).IsRegular ∧ δ < L n j) ∧
      ∀ j ∈ range e, ∀ n, HasTrueCofinality
        (frame (horizontalRow k n) (innerCutLaw x j)) (length (L n j)) := by
  classical
  letI : Nonempty (Point δ) := ⟨i⟩
  choose! t d hp using w.layers
  let W (j : Point δ) : ℕ → Cardinal.{u} :=
    fun n => Nat.casesOn (motive := fun _ => Cardinal.{u}) n (B j 0) (d j)
  let L n j := if j ∈ range e then W j n else horizontalRow k n j
  refine ⟨L,?_,?_⟩
  · intro n j
    by_cases hj : j ∈ range e
    · rw [show L n j = W j n from if_pos hj]
      cases n with
      | zero => exact (hp j hj).label_size h 0
      | succ n => exact (hp j hj).screen_size h n
    rw [show L n j = horizontalRow k n j from if_neg hj]
    exact ⟨rowArray_regular h.aleph (j,n),(h.large j).trans (base_lt_horizontalRow _ _ _)⟩
  intro j hj n
  rw [show L n j = W j n from if_pos hj]
  cases n with
  | zero => exact (hp j hj).actual 0
  | succ n => exact (hp j hj).screen.actual n

end InfinitaryCombinatorics.PCF
