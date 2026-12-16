import InfinitaryCombinatorics.PCF.OrderedGapLaw

/-!
# Owner-dependent generator tests, including the terminal address
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C S E : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}
  {V : Point δ → Ideal (Point δ)} {q y : Point δ → Point δ}
  {r : Point δ → ℕ} {i j : Point δ}

theorem OrderedGap.lift_test (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (hj : j ∈ E) (hτ : τ < μ)
    (n : ℕ) (he : (V j).Eventually fun l => (l,n) ∈ G τ) : (j,n) ∈ G τ := by
  obtain ⟨hV,hA⟩ := w.active j hj
  cases n with
  | zero => exact hA.terminal ha hw hG w.trace hV hτ he
  | succ n => exact hA n τ hτ he

/-- Even the height and the generator being tested may vary with
the owner. Neither is allowed to vary freely inside its gap. -/
theorem OrderedGap.pointwise (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (he : J.Eventually E)
    (r : Point δ → ℕ) (b : Point δ → Cardinal.{u}) :
    (J.fubini V).Eventually fun l =>
      b (q l) < μ → (l,r (q l)) ∈ G (b (q l)) → (q l,r (q l)) ∈ G (b (q l)) := by
  classical
  apply (Ideal.fubini_eventually_iff J V _).mpr
  apply J.eventually_mono he
  intro j hj
  by_cases h : (V j).Eventually fun l => (l,r j) ∈ G (b j)
  · apply (V j).eventually_mono (w.inside hj)
    intro l hl
    rw [hl.2.2.2.1]
    exact fun hb _ => w.lift_test ha hw hG hj hb _ h
  have hs : (V j).Small (fun l => (l,r j) ∈ G (b j)) :=
    ((w.ultra j).small_or_compl_small _).resolve_right h
  have ht : (V j).Eventually fun l => (l,r j) ∉ G (b j) :=
    (V j).subset_small hs (fun _ hx => not_not.mp hx)
  apply (V j).eventually_mono ((V j).eventually_and (w.inside hj) ht)
  intro l hl
  rw [hl.1.2.2.2.1]
  exact fun _ h' => (hl.2 h').elim

theorem OrderedGap.transfer (w : OrderedGap k μ G C E d y q V)
    (ha : ∀ j, ℵ₀ ≤ k j)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hG : JechSystem (rowArray k) G) (he : J.Eventually E)
    (hle : (J.fubini V).Le U) (hτ : τ < μ)
    (h : U.Eventually fun l => (l,r (q l)) ∈ G τ) :
    (U.pushforward q).Eventually fun j => (j,r j) ∈ G τ := by
  have hp : U.Eventually (fun l => τ < μ → (l,r (q l)) ∈ G τ → (q l,r (q l)) ∈ G τ) :=
    hle _ (w.pointwise ha hw hG he r (fun _ => τ))
  exact U.eventually_mono (U.eventually_and hp h) fun _ hl => hl.1 hτ hl.2

end InfinitaryCombinatorics.PCF
