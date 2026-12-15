import InfinitaryCombinatorics.PCF.BarrierTrace

/-!
# The first finite block at a genuine terminal cut

When the value is strictly between the base and its ω-limit,
a descending graph staircase is forced. The alternative of a
higher terminal value is deliberately kept separate.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)} {m n : ℕ}

def TerminalStair (k : Point δ → Cardinal.{u}) (C : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (m : ℕ) : Prop :=
  Order.cof (Iio i) = ℵ₀ ∧ ∃ (hi : ∃ t, t < i) (X : Set (Point δ)),
    X ⊆ C ∩ Iio i ∧ U.Eventually X ∧
    ∃ (e : ℕ → Point δ) (p : ℕ → Point δ → ℕ) (b c : ℕ → Cardinal.{u}),
      StrictMono e ∧ (∀ n, e n ∈ X) ∧ (∀ j < i, ∃ n, j < e n) ∧
      let W := (Ideal.finiteSet ℕ).pushforward e
      HasTrueCofinality (frame (horizontalRow k 0) W) (length (finStep (k i) (m+1))) ∧
      BarrierValues k (cutWindow X i hi) W (k i) m p b c ∧
      ((∃ n, c n < omegaStep (k i) ∧ Order.succ (omegaStep (k i)) ≤ b n) ∨
      ((∀ n, b n < omegaStep (k i)) ∧
        (∀ n, ∃ l, ∀ j ≥ l, b n < b j ∧ W.Eventually fun x => p j x < p n x) ∧
        HasTrueCofinality (frame (fun l : ULift.{u} ℕ => b l.down)
          (SetIdeal.ofFilter Filter.atTop)) (length (Order.succ (omegaStep (k i))))))

theorem CutLaw.stair (h : CutLaw C i U) (hm : μ.IsSingular)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j) (hb : ∀ j, k j < μ)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U)
      (length (finStep (k i) (m+1)))) : TerminalStair k C i U m := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx)
  obtain ⟨Y,hy,hY,hF⟩ := h.finiteWindow hm hk hp hb hc hg hl hx.1 hs hw hr ht
  obtain ⟨hω,e,p,b,c,he,hey,hco,hτ,hv⟩ := hF.trace hx
  exact ⟨hω,hx.1,Y,hy,hY,e,p,b,c,he,hey,hco,hτ,hv,hv.turn (hk i) (hw i)⟩

end InfinitaryCombinatorics.PCF
