import InfinitaryCombinatorics.PCF.SharedHighTransfer

/-!
# Tail laws on a strict outer ladder and their actual readings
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
  {D : Set (Point δ)} {d N : ℕ}

theorem StrictBlockLadder.without_first (w : StrictBlockLadder k E i a f c) :
    i ∈ StrictLimitPoints (range (fun s => f (s+1))) := by
  refine ⟨⟨f 0,(w.sites 0).2⟩,fun l hl => ?_⟩
  have h := w.finalSeg l hl
  have he : ∃ n, l < f n := by
    by_contra! h'
    exact (Ideal.finiteSet_isProper (I := ℕ)).not_eventually_of_forall_not
      (fun n hlt => (h' n).not_gt hlt) h
  obtain ⟨n,hn⟩ := he
  exact ⟨f (n+1),mem_range_self n,hn.trans (w.increasing (Nat.lt_succ_self n)),
    (w.sites (n+1)).2⟩

theorem StrictBlockLadder.all_range (w : StrictBlockLadder k E i a f c)
    (hu : CutLaw (range (fun s => f (s+1))) i U) :
    ∃ τ, FullRowsOn k U i a τ := by
  have hl : ((Ideal.finiteSet ℕ).pushforward f).Le U := by
    intro A hA
    have h' : U.Eventually fun j => ¬ A j := by
      apply hu.eventually_off_finite
      refine ((show {s | A (f s)}.Finite from hA).image f).subset ?_
      rintro _ ⟨⟨s,rfl⟩,hs⟩
      exact ⟨s+1,not_not.mp hs,rfl⟩
    exact U.subset_small h' fun _ h => not_not.mpr h
  refine ⟨c 0,w.stable _ hu.ultra hl 0,w.higher,fun n hn => ?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨c (s+1),(w.late s).2,w.stable _ hu.ultra hl (s+1),(w.late s).1⟩

theorem StrictBlockLadder.avoids (w : StrictBlockLadder k E i a f c)
    (h : CutRowData k μ G C) (hn : a ≤ n) (hn' : 0 < n) :
    ∃ N, ∀ s > N, (f s,n+1) ∉ G (horizontalRow k 0 i) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  let J := (Ideal.finiteSet ℕ).pushforward f
  have he : J.Eventually fun j => (j,a+r+1) ∉ G (horizontalRow k 0 i) := by
    by_contra hm
    obtain ⟨V,hV,hle,hg⟩ := (SetIdeal.positive_iff_ultra J
      {l | (l,a+r+1) ∈ G (horizontalRow k 0 i)}).mp
        (fun hsmall => hm (J.subset_small hsmall fun _ => not_not.mp))
    have hb := pairedRow_le_of_generator (h := fun _ => a+r) h.aleph h.size h.system
      hV (w.stable _ hV hle (r+1)) hg
    have hgt : horizontalRow k 0 i < finStep (omegaStep (k i)) (a+r+1) :=
      finStep_strictMono _ (Nat.succ_lt_succ hn')
    exact hgt.not_ge ((w.late r).1.trans hb)
  have hx : {s | ¬(f s,a+r+1) ∉ G (horizontalRow k 0 i)}.Finite := he
  obtain ⟨N,hN⟩ := hx.bddAbove
  exact ⟨N,fun s hs h' => hs.not_ge (hN (a := s) (not_not.mpr h'))⟩

end InfinitaryCombinatorics.PCF
