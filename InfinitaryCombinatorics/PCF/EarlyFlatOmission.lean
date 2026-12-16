import InfinitaryCombinatorics.PCF.SplitTrueProfiles

/-!
# A uniform first-block exclusion for every finite set of flattened rows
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

/-- The number R' depends on the actual law but precedes all scales,
cuts and requested first-block indices. It does not use a choice of
extensions of the law. -/
def EarlyFlatOmission (k : Point δ → Cardinal.{u}) (i : Point δ)
    (U : Ideal (Point δ)) (a R' : ℕ) : Prop :=
  ∀ r ≥ R', ∀ l ≤ a, ¬HasTrueCofinality
    (frame (fun j => finStep (k j) (l+1)) U) (length (finStep (k i) (r+1)))

theorem early_flat_omission (k : Point δ → Cardinal.{u}) (i : Point δ)
    (U : Ideal (Point δ)) (a : ℕ) : ∃ R', EarlyFlatOmission k i U a R' := by
  classical
  let P (l r : ℕ) := HasTrueCofinality
    (frame (fun j => finStep (k j) (l+1)) U) (length (finStep (k i) (r+1)))
  have step (l : ℕ) : ∃ t : ℕ, ∀ r ≥ t, ¬P l r := by
    by_cases h : ∃ r, P l r
    · obtain ⟨r,hr⟩ := h
      exact ⟨r+1,fun s hs h' => ((finStep_strictMono (k i))
        (Nat.succ_lt_succ (show r < s from hs))).ne (unique_tcf _ hr h')⟩
    exact ⟨0,fun r _ h' => h ⟨r,h'⟩⟩
  choose t ht using step
  refine ⟨(Finset.range (a+1)).sup t,fun r hr l hl =>
    ht l r ((Finset.le_sup (f := t) (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans hr)⟩

end InfinitaryCombinatorics.PCF
