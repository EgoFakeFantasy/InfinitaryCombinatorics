import InfinitaryCombinatorics.PCF.FirstGapProducts

/-!
# Two true iterated products at the tight gap, calculated independently
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}

/-- The two orders can have unrelated proper inner ideals extending
the indicated tails. We calculate both tcf's rather than identify
the two ideals. -/
theorem FirstGapLadder.two_orders (p : FirstGapLadder k μ S i t a e c)
    (hk : ∀ j, ℵ₀ ≤ k j) (hg : StrictMono k) (ht : horizontalRow k 0 t < μ)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (he : c 0 = horizontalRow k 0 t) (hY : #Y ≤ ℵ₀)
    (hK : K.IsProper) (hr : ∀ n, K.Eventually fun y => n ≤ r y)
    (hu : U.IsProper) (hle : ((Ideal.finiteSet ℕ).pushforward e).Le U)
    {W : Y → Ideal (Point δ)} (hW : ∀ y, (W y).IsProper)
    (hWe : ∀ y, ((Ideal.finiteSet ℕ).pushforward e).Le (W y))
    {L : Point δ → Ideal Y} (hL : ∀ j, (L j).IsProper)
    (hLr : ∀ j n, (L j).Eventually fun y => n ≤ r y) :
    HasTrueCofinality (frame (fun z : Σ _ : Y, Point δ => finStep (k z.2) (a+r z.1+2))
      (sumIdeal K W)) (length (c 0)) ∧
    HasTrueCofinality (frame (fun z : Σ _ : Point δ, Y => finStep (k z.1) (a+r z.2+2))
      (sumIdeal U L)) (length (c 0)) := by
  have hreg (j) : (horizontalRow k 0 j).IsRegular := rowArray_regular hk (j,0)
  have hc0 : (c 0).IsRegular := he.symm ▸ hreg t
  have hh (j y) := finStep_regular (hk j) (a+r y+1)
  have hw' (y) : HasTrueCofinality (frame (fun j => finStep (k j) (a+r y+2)) (W y))
      (length (c (r y+2))) :=
    p.toStationRowLadder.slot_extension hk (hW y) (hWe y) (r y+2)
  have hl (j) : HasTrueCofinality (frame (fun y => finStep (k j) (a+r y+2)) (L j))
      (length (horizontalRow k 0 j)) := by
    refine tcf_of_minimal_pp (omegaStep_singular (hk j)) (hw j)
      (hY.trans_lt ((hk j).trans_lt (lt_omegaStep _))) (hh j)
      (fun _ => finStep_lt_omegaStep _ _) (hL j) ?_
    intro ξ hξ
    obtain ⟨n,hn⟩ := below_omegaStep hξ
    exact (L j).eventually_mono (hLr j n) fun y hy =>
      hn.trans_le ((finStep_strictMono (k j)).monotone (by omega))
  refine ⟨tcf_sumIdeal (a := fun y => c (r y+2))
    (b := fun y j => finStep (k j) (a+r y+2)) hK hW
    (fun y => true_length_regular (fun j => hh j y) (hW y) (hw' y))
    (fun y j => hh j y) hc0 hw' (p.height_product hk hg ht hw he hY hK hr),
    tcf_sumIdeal (a := horizontalRow k 0) (b := fun j y => finStep (k j) (a+r y+2))
      hu hL hreg hh hc0 hl (p.toStationRowLadder.slot_extension hk hu hle 0)⟩

end InfinitaryCombinatorics.PCF
