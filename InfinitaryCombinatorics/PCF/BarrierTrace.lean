import InfinitaryCombinatorics.PCF.BarrierTurn

/-!
# The same Fréchet ladder carries every barrier

An individual terminal trace forces barriers at every higher
finite level. Both sides of all adjacent drops are retained
simultaneously when passing to one Fréchet ladder.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)} {m n : ℕ}

variable {hi : ∃ t, t < i}

theorem FiniteWindow.trace (h : FiniteWindow k (cutWindow X i hi) (k i) m)
    (hx : i ∈ StrictLimitPoints C) :
    Order.cof (Iio i) = ℵ₀ ∧
      ∃ (e : ℕ → Point δ) (p : ℕ → Point δ → ℕ) (b c : ℕ → Cardinal.{u}),
        StrictMono e ∧ (∀ n, e n ∈ X) ∧ (∀ j < i, ∃ n, j < e n) ∧
        let W := (Ideal.finiteSet ℕ).pushforward e
        HasTrueCofinality (frame (horizontalRow k 0) W) (length (finStep (k i) (m+1))) ∧
        BarrierValues k (cutWindow X i hi) W (k i) m p b c := by
  classical
  choose p hp using fun n => h.barrier (N := m+1+n) (by omega)
  let q (x : Bool × ℕ) (j : Point δ) := if x.1 then p x.2 j + 1 else p x.2 j
  let a (x) := pairedRow k (q x)
  have hr (x j) : (a x j).IsRegular := finStep_regular (h.base _) _
  have hw (x j) : #(Point δ) < a x j := (h.width j).trans (lt_finStep_succ _ _)
  obtain ⟨e,d,hinc,he,hl,ht,hv⟩ :=
    cutWindow.read_many h.proper (hp 0).diverges a hr hw
  let W := (Ideal.finiteSet ℕ).pushforward e
  have hwp : W.IsProper := Ideal.finiteSet_isProper.pushforward _
  have hterm : HasTrueCofinality (frame (horizontalRow k 0) W)
      (length (finStep (k i) (m+1))) :=
    tcf_of_all_extensions (fun j => rowArray_regular h.base (j,0))
      (fun j => (h.width j).trans (base_lt_horizontalRow k 0 j))
      hwp (fun V hv' hl' => h.target V hv' (fun S hs => hl' _ (hl S hs)))
  exact ⟨cutWindow.cof h.proper hx (hp 0).diverges,
    e,p,(fun n => d (false,n)),(fun n => d (true,n)),hinc,he,
    cutWindow.cofinal_ladder hl,hterm,h,hwp,hl,hp,
    (fun n => ht (false,n)),(fun n => ht (true,n)),
    fun V hV hL n => ⟨hv V hV hL (false,n),hv V hV hL (true,n)⟩⟩

end InfinitaryCombinatorics.PCF
