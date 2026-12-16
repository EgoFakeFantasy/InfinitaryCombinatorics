import InfinitaryCombinatorics.PCF.CutHatLevel

/-!
# A strict jump at the same law is exactly avoidance of this finite test
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
theorem CutRowData.jump_hat_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (w : CutLaw E i U)
    (hn : 0 < n)
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) U) (length τ)) :
    finStep (omegaStep (k i)) (n+1) ≤ τ ↔
      U.Eventually fun j => (j,n+1) ∉ cutHats k G i := by
  have hl : horizontalRow k 0 i < finStep (omegaStep (k i)) (n+1) :=
    finStep_strictMono _ (Nat.succ_lt_succ hn)
  constructor
  · intro he
    have hs : U.Small (fun j => (j,n+1) ∈ cutHats k G i) :=
      (w.ultra.small_iff_not_eventually _).mpr
        fun hh => (hl.trans_le he).not_ge (h.hats_ceiling w.ultra ht hh)
    exact U.subset_small hs fun _ hj => not_not.mp hj
  intro he
  refine le_of_not_gt fun hh => ?_
  obtain ⟨m,_,rfl⟩ := h.short_level q hd w ht hh
  exact w.ultra.1.not_eventually_of_forall_not (fun _ hj => hj.1 ⟨m+1,hj.2⟩)
    (U.eventually_and he (h.row_hat w.ultra ht))

theorem CutRowData.short_hat_iff (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (w : CutLaw E i U)
    (hn : 0 < n)
    (ht : HasTrueCofinality (frame (horizontalRow k (n+1)) U) (length τ))
    (hi : ∀ r ≥ n, (i,r+1) ∈ G (horizontalRow k 0 i)) :
    τ < finStep (omegaStep (k i)) (n+1) ↔
      U.Eventually fun j => (j,n+1) ∈ G (horizontalRow k 0 i) := by
  refine ⟨fun hh => h.single_hat_of_short q hd w ht hh hi,fun hh => ?_⟩
  have hl : horizontalRow k 0 i < finStep (omegaStep (k i)) (n+1) :=
    finStep_strictMono _ (Nat.succ_lt_succ hn)
  exact (h.hats_ceiling w.ultra ht (U.eventually_mono hh fun _ hj => ⟨0,hj⟩)).trans_lt hl

end InfinitaryCombinatorics.PCF
