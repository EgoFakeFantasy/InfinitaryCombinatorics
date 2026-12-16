import InfinitaryCombinatorics.PCF.LowCutAtlas

/-!
# One finite screen at each source successor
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
  {v : ℕ → Point δ → Cardinal.{u}} {A : Point δ × ℕ → Cardinal.{u}}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {H g : Point δ → ℕ}

/-- The auxiliary labels are used only at (i,r); the final diagonal
will take the original cofinalities v r j themselves. -/
def LowCutPass (k : Point δ → Cardinal.{u}) (i : Point δ) (e : ℕ → Point δ)
    (v : ℕ → Point δ → Cardinal.{u}) (A : Point δ × ℕ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (r : ℕ) (j : Point δ) : Prop :=
  v r j = A (j,r) ∧ k (e r) < v r j ∧
  ((i,r) ∈ B (horizontalRow k 0 i) → (j,r) ∈ B (horizontalRow k 0 i)) ∧
  ∀ q < r, (j,r) ∉ B (finStep (k i) (q+1))

theorem LowCutRows.pass (w : LowCutRows k i R e v) (y : LowCutAtlas k i R e v A)
    (hB : JechSystem A B) (he : ∀ r, k (e r) < k i) (r : ℕ) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually (LowCutPass k i e v A B r) := by
  let J := (Ideal.finiteSet ℕ).pushforward e
  have hj : J.IsProper := Ideal.finiteSet_isProper.pushforward _
  have ht := tcf_of_eventual_eq (w.regular r) (fun j => y.regular (j,r))
    hj (true_length_regular (w.regular r) hj (w.actual r)) (y.agree r) (w.actual r)
  have hw := (hB.readout_iff y.regular y.prog y.size hj (fun j => (j,r))).mp ht
  have hc (s : ℕ) (hs : s ≤ r) :
      J.Eventually fun j => ∀ q < s, (j,r) ∉ B (finStep (k i) (q+1)) := by
    induction s with
    | zero => exact J.eventually_of_forall fun _ q hq => (Nat.not_lt_zero q hq).elim
    | succ m ih =>
      have hl := hw.2 _ (finStep_strictMono (k i)
        (show m+1 < R+r+1 by omega))
      apply J.eventually_mono (J.eventually_and (ih (by omega)) hl)
      intro j h q hq
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hq) with h'|rfl
      · exact h.1 q h'
      exact h.2
  apply J.eventually_mono (J.eventually_and (y.agree r)
    (J.eventually_and (w.large r _ (he _)) (J.eventually_and hw.1 (hc _ le_rfl))))
  rintro j ⟨h₁,h₂,h₃,h₄⟩
  refine ⟨h₁,h₂,fun h => hB.transitive _ (i,r) h ?_,h₄⟩
  rw [y.anchor]
  exact h₃

end InfinitaryCombinatorics.PCF
