import InfinitaryCombinatorics.PCF.DoubleRowSource

/-!
# Actual row values on every proper extension of the Fréchet sum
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

theorem DoubleRowSource.products (w : DoubleRowSource k T X i P e x q L b c z)
    (ha : ∀ j, ℵ₀ ≤ k j) :
    FullReturnProducts k e e x c b := by
  have hp := Ideal.finiteSet_isProper.pushforward e
  have hs := w.split hp (fun _ h => h)
  refine ⟨w.increasing,fun m => mem_range_self m,fun _ h => h,hs.proper_flat,?_,w.direct⟩
  intro n
  have hr (j) := (w.size n j).1
  have hw (j) : (horizontalRow k n j).IsRegular := rowArray_regular ha (j,n)
  obtain ⟨Φ,hΦ⟩ := hs.order hr hw (fun j hj => (w.inner j hj).actual n)
  exact (hΦ.tcf hp hs.proper_flat hr hw).mp (w.over n)

theorem DoubleRowSource.leaf_tail (w : DoubleRowSource k T X i P e x q L b c z)
    (hU : U.IsUltrafilterDual)
    (hle : (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Le U) :
    CutLaw X i U := by
  refine ⟨hU,hle _ ?_,fun j hj => hle _ ?_⟩
  · refine (Ideal.finiteSet ℕ).eventually_of_forall fun t => ?_
    have hp := w.inner (e t) (mem_range_self t)
    exact (Ideal.finiteSet ℕ).eventually_of_forall fun l =>
      ⟨(hp.sites l).1,lt_trans (show x (e t) l < e t from (hp.sites l).2) (show e t < i from (w.outer t).2)⟩
  have he : ((Ideal.finiteSet ℕ).pushforward e).Eventually (range e) :=
    (Ideal.finiteSet ℕ).eventually_of_forall fun l => mem_range_self l
  let J := (Ideal.finiteSet ℕ).pushforward e
  exact J.eventually_mono (J.eventually_and he (w.cofinal _ hj))
    fun l hl => (w.inner l hl.1).finalSeg _ hl.2

end InfinitaryCombinatorics.PCF
