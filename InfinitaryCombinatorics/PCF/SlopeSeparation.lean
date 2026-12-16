import InfinitaryCombinatorics.PCF.SlopeBasis

/-!
# One increasing threshold for both alternatives
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

theorem slope_majorant (u v : ℕ → ℕ) :
    ∃ F : ℕ → ℕ, StrictMono F ∧ (∀ x, x < F x) ∧ (∀ x, u x ≤ F x) ∧ ∀ x, v x ≤ F x := by
  let d (x : ℕ) := (Finset.range (x+1)).sup fun n => max (u n) (v n)
  have hm : Monotone d := fun _ _ h => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))
  have hx (x : ℕ) : max (u x) (v x) ≤ d x :=
    Finset.le_sup (f := fun n => max (u n) (v n)) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  refine ⟨fun x => d x+x+1,fun x y h => ?_,fun x => ?_,fun x => ?_,fun x => ?_⟩
  all_goals dsimp only
  · have h' := hm h.le
    omega
  · omega
  · have hu := le_of_max_le_left (hx x)
    omega
  have hv := le_of_max_le_right (hx x)
  omega

theorem slopeIdeal.cutoff {d : Point δ → ℕ} (h : CutRowData k μ G C)
    (hi : Function.Injective e) (hd : ∀ x, d (e x) ≤ D x)
    (ht : HasTrueCofinality
      (frame (rowArray k) (heightSlab ((Ideal.finiteSet ℕ).pushforward e) r d)) (length τ)) :
    HasTrueCofinality (frame (rowArray k) (slopeIdeal e r D)) (length τ) := by
  have hp := Ideal.finiteSet_isProper.pushforward e
  apply slope_extension (rowArray_regular h.aleph) (heightSlab.proper hp)
    (heightSlab.proper hp) _ ht
  exact heightSlab.mono (ladder_height_le hi d D ⟨0,fun x _ => hd x⟩)

def SlopeAlternative (k : Point δ → Cardinal.{u}) (i t : Point δ)
    (e : ℕ → Point δ) (a : ℕ) (τ : Cardinal.{u}) : Prop :=
  SeparatedSlopes k e a τ (horizontalRow k 0 t) ∨
    (∃ χ, SlopeFrontier k i t e a (fastHeights a) τ χ) ∨
    ∃ χ, SlopeFrontier k i t e a (fastStations e a) (horizontalRow k 0 t) χ

theorem FirstGapLadder.slopes (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hf : SlopeBlock k t a c) :
    SlopeAlternative k i t e a (c 0) := by
  rcases SlopeSite.fast.alternative p h (p.fast_basis h) with ⟨d,hd⟩|h1
  · rcases (SlopeSite.slow p.increasing.injective).alternative p h
        (p.slow_basis h hf) with ⟨b,hb⟩|h2
    · obtain ⟨F,hF,hx,hf',hg'⟩ := slope_majorant (d ∘ e) (b ∘ e)
      exact Or.inl ⟨F,hF,hx,slopeIdeal.cutoff h p.increasing.injective hf' hd,
        slopeIdeal.cutoff h p.increasing.injective hg' hb⟩
    exact Or.inr (Or.inr h2)
  exact Or.inr (Or.inl h1)

end InfinitaryCombinatorics.PCF
