import InfinitaryCombinatorics.PCF.SharedCutSpine

/-!
# Keeping nearly all inner points while synchronizing the first s signed tests
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U K : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}

/-- The implication inside the last conjunct is deliberate: at a
particular owner, the eventual inner answer to a fixed test need not
yet coincide with the eventual outer answer. -/
def signedCell (e : ℕ → Point δ) (x : Point δ → ℕ → Point δ)
    (q : Point δ → Point δ) (V : ℕ → Point δ → Prop) (s : ℕ) : Set (Point δ) :=
  {l | l ∈ range (x (e s)) ∧ l < e s ∧ q l = e s ∧ l ∉ range e ∧
    (∀ m < s, e m < l) ∧ ∀ m < s, (innerCutLaw x (e s)).Eventually (V m) → V m l}

theorem DoubleRowSource.signed_cell (w : DoubleRowSource k T X i P e x q L b c z)
    (V : ℕ → Point δ → Prop) (s : ℕ) :
    (innerCutLaw x (e s)).Eventually (signedCell e x q V s) := by
  let D := innerCutLaw x (e s)
  have hp := w.inner _ (mem_range_self s)
  have hr : D.Eventually fun l => l ∈ range (x (e s)) ∧ l < e s :=
    (Ideal.finiteSet ℕ).eventually_of_forall fun m => ⟨mem_range_self m,(hp.sites m).2⟩
  have he (t : ℕ) : D.Eventually fun l => ∀ m < t, D.Eventually (V m) → V m l := by
    induction t with
    | zero => exact D.eventually_of_forall fun _ _ h0 => False.elim (Nat.not_lt_zero _ h0)
    | succ t ih =>
      have h : D.Eventually fun l => D.Eventually (V t) → V t l := by
        by_cases htv : D.Eventually (V t)
        · exact D.eventually_mono htv fun _ h _ => h
        exact D.eventually_of_forall fun _ ht => False.elim (htv ht)
      refine D.eventually_mono (D.eventually_and ih h) fun _ hl m hm => ?_
      rcases (Nat.lt_succ_iff.mp hm).eq_or_lt with rfl|hlt
      · exact hl.2
      exact hl.1 _ hlt
  have hl : D.Eventually fun l => ∀ m < s, e m < l := by
    have aux (t : ℕ) (ht : t ≤ s) : D.Eventually fun l => ∀ m < t, e m < l := by
      cases t with
      | zero => exact D.eventually_of_forall fun _ _ h0 => False.elim (Nat.not_lt_zero _ h0)
      | succ t =>
        exact D.eventually_mono (hp.finalSeg _ (w.increasing ht))
          fun _ h m hm => (w.increasing.monotone (Nat.lt_succ_iff.mp hm)).trans_lt h
    exact aux s le_rfl
  exact D.eventually_mono (D.eventually_and (D.eventually_and hr (w.cells _ (mem_range_self s)))
    (D.eventually_and hl (he s))) fun _ hh =>
      ⟨hh.1.1.1,hh.1.1.2,hh.1.2.1,hh.1.2.2,hh.2⟩

end InfinitaryCombinatorics.PCF
