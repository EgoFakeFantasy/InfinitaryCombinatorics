import InfinitaryCombinatorics.PCF.MarginRecurrence

/-!
# Interleave the original witnesses with returned owners on one strict ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

/-- Owners interlace a subsequence of the original source points.
Their first n requirements are paid by that very source. -/
structure MarginPairs (T : Set (Point δ)) (P : ℕ → Point δ → Point δ → Prop)
    (i : Point δ) (f e q : ℕ → Point δ) : Prop where
  original : ∀ m, q m ∈ range f
  owners : ∀ m, e m ∈ T
  bounded : ∀ m, e m < i
  lower : ∀ m, q m < e m
  upper : ∀ m, e m < q (m+1)
  hit : ∀ m, ∀ n ≤ m, P n (e m) (q m)

theorem MarginReturns.pairs (h : MarginReturns T P i)
    (he : ∀ m, f m < i)
    (ht : ∀ l < i, K.Eventually fun j => l < j)
    (hr : K.Eventually (range f)) (hk : K.IsProper)
    (hp : ∀ n, K.Eventually (P n i)) :
    ∃ e y, MarginPairs T P i f e y := by
  have joint (n : ℕ) : K.Eventually fun l => ∀ m ≤ n, P m i l := by
    induction n with
    | zero =>
      exact K.eventually_mono (hp 0) fun _ h m hm => (Nat.eq_zero_of_le_zero hm).symm ▸ h
    | succ n ih =>
      refine K.eventually_mono (K.eventually_and ih (hp (n+1))) ?_
      intro l hl m hm
      rcases hm.eq_or_lt with rfl|hm
      · exact hl.2
      exact hl.1 m (Nat.le_of_lt_succ hm)
  let L := Iio i
  have step (n : ℕ) (b : L) : ∃ p : Point δ × L, p.1 ∈ range f ∧ b.val < p.1 ∧
      p.2.val ∈ T ∧ p.1 < p.2.val ∧ ∀ m ≤ n, P m p.2.val p.1 := by
    have hl : ∃ l, l ∈ range f ∧ b.val < l ∧ ∀ m ≤ n, P m i l := by
      by_contra! hn
      apply hk.not_eventually_false
      refine K.eventually_mono (K.eventually_and hr (K.eventually_and
        (ht _ b.property) (joint n))) ?_
      intro l hl
      obtain ⟨m,hm,hh⟩ := hn l hl.1 hl.2.1
      exact hh (hl.2.2 m hm)
    obtain ⟨l,hf,hl,hm⟩ := hl
    have hi : l < i := by
      obtain ⟨k,rfl⟩ := hf
      exact he k
    obtain ⟨j,hj,h',hj',hd⟩ := h n l hi hm
    exact ⟨⟨l,⟨j,hj'⟩⟩,hf,hl,hj,h',hd⟩
  choose w hw using step
  let p : ℕ → Point δ × L := Nat.rec (w 0 ⟨f 0,he 0⟩) (fun m p => w (m+1) p.2)
  have hp (m) : (p m).1 ∈ range f ∧ (p m).2.val ∈ T ∧
      (p m).1 < (p m).2.val ∧ ∀ n ≤ m, P n (p m).2.val (p m).1 := by
    have hx : ∃ b, p m = w m b := by
      cases m with
      | zero => exact ⟨⟨f 0,he 0⟩,rfl⟩
      | succ n => exact ⟨(p n).2,rfl⟩
    obtain ⟨b,hb⟩ := hx
    rw [hb]
    exact ⟨(hw m b).1,(hw m b).2.2⟩
  exact ⟨fun m => (p m).2.val,fun m => (p m).1,fun m => (hp m).1,
    fun m => (hp m).2.1,fun m => (p m).2.property,fun m => (hp m).2.2.1,
    fun m => (hw (m+1) (p m).2).2.1,fun m => (hp m).2.2.2⟩

end InfinitaryCombinatorics.PCF
