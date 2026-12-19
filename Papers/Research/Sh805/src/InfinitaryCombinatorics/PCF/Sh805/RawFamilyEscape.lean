import InfinitaryCombinatorics.PCF.Sh805.StationaryGapLaws

/-!
# One stripe of raw inputs avoids the entire unshifted cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}

theorem RawCutStripe.disjoint (p : RawCutStripe k G i X d) (f : FrozenTrace k G C i D) :
    Disjoint X (cutSlice C i D) :=
  Set.disjoint_left.mpr fun l hx hl => p.terminal l hx 0 (f.read l hl 0)

end InfinitaryCombinatorics.PCF

/-!
# Actual upper and lower readings for arbitrary product laws on the stripe
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
theorem RawCutStripe.interval (p : RawCutStripe k G i X d)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (f : FrozenTrace k G C i D) (hX : X ⊆ E)
    (hj : StripeStation C i D j) (ht : j ∈ T) (hx : j ∈ StrictLimitPoints X)
    (hI : ∀ z, #I < rowArray k z) (w : StripeLaw X d j K r)
    (hv : HasTrueCofinality (frame (rowArray k ∘ r) K) (length ν)) :
    horizontalRow k 0 j < ν ∧ ν ≤ b j := by
  refine ⟨p.above h f hj hI hx w hv,le_of_not_gt fun hn => ?_⟩
  have ha := ((h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) hI w.proper r).mp hv).2 (b j) hn
  apply w.proper.not_eventually_of_forall_not _ (K.eventually_and w.sites ha)
  intro l hl
  exact hl.2 (h.system.transitive (b j) ((r l).1,0)
    ((q.table.active j (q.active ht)).cover _ (hX hl.1.1) hl.1.2.1)
    (p.pairs h hl.1.1 hl.1.2.2).1)

/-- In particular all selectors, on each initially given ultrafilter,
have actual regular readings in this interval. -/
theorem RawCutStripe.select (p : RawCutStripe k G i X d)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (f : FrozenTrace k G C i D) (hX : X ⊆ E)
    (hj : StripeStation C i D j) (ht : j ∈ T)
    (hU : CutLaw X j U) {v : Point δ → ℕ} (hv : ∀ l ∈ X, v l = 0 ∨ d < v l) :
    ∃ ν, ν.IsRegular ∧ horizontalRow k 0 j < ν ∧ ν ≤ b j ∧
      HasTrueCofinality (frame (fun l => horizontalRow k (v l) l) U) (length ν) := by
  obtain ⟨ν,hν,hv'⟩ := ultra_tcf_indexed
    (a := fun l => horizontalRow k (v l) l) (fun l => rowArray_regular h.aleph (l,v l)) hU.ultra
  have hy := p.interval q h f hX hj ht hU.strict_limit
    (PeakReadings.point_size h.aleph h.size) (hU.stripe hv) hv'
  exact ⟨ν,hν,hy.1,hy.2,hv'⟩

end InfinitaryCombinatorics.PCF

/-!
# Every fixed late positive row lands inside a genuine address gap
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
theorem RawCutStripe.gap_row (p : RawCutStripe k G i X d)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (f : FrozenTrace k G C i D) (hX : X ⊆ E) (hc : X ⊆ C)
    (a : GapAddresses k b T S g) (hs : j ∈ S) (hj : j ∈ cutSlice C i D)
    (hU : CutLaw X j U) (hd : d ≤ n) (hn : 0 < n) :
    ∃ t, j < t ∧ omegaStep (k j) ≤ k t ∧ omegaStep (k t) ≤ omegaStep (k (g j)) ∧
      horizontalRow k 0 j < finStep (k t) (n+1) ∧ finStep (k t) (n+1) < omegaStep (k (g j)) ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length (finStep (k t) (n+1))) := by
  have ht := a.sub hs
  obtain ⟨ν,hν,hl,hb,hv⟩ := p.select q h f hX (Or.inr hj) ht hU (v := fun _ => n+1)
    (fun _ _ => Or.inr (Nat.lt_succ_of_le hd))
  have hμ := hb.trans_lt (q.table.active j (q.active ht)).below
  obtain ⟨t,he⟩ := h.rows n ν hμ ⟨U,hU.ultra,fun hx =>
    (hU.ultra.small_iff_not_eventually _).mp hx
      (U.eventually_mono hU.sites fun _ hy => hc hy.1),hv⟩
  change finStep (k t) (n+1) = ν at he
  rw [← he] at hl hb hv
  have hs' := omegaStep_singular (h.aleph j)
  have hm : omegaStep (k j) ≤ k t := le_of_not_gt fun hy =>
    (finStep_lt hy hs' (n+1)).not_ge ((Order.lt_succ _).trans hl).le
  rw [← a.value j hs] at hb
  have hu : finStep (k t) (n+1) < omegaStep (k (g j)) := by
    have hh := omegaStep_singular (h.aleph (g j))
    apply finStep_lt _ hh
    by_contra! hn'
    have heq : finStep (k t) n = omegaStep (k (g j)) := by
      have hlow : omegaStep (k (g j)) ≤ finStep (k t) n :=
        hn'.trans ((finStep_strictMono _).monotone (Nat.zero_le n))
      exact le_antisymm (Order.succ_le_succ_iff.mp (by rw [finStep_succ] at hb; exact hb)) hlow
    rcases n with _|n
    · exact Nat.lt_irrefl _ hn
    exact hh.not_isRegular (heq ▸ finStep_regular (h.aleph t) n)
  have ht' := lt_trans (base_lt_horizontalRow k (n+1) t) hu
  exact ⟨t,h.strict.lt_iff_lt.mp ((lt_omegaStep _).trans_le hm),hm,
    omegaStep_le ht' (omegaStep_singular (h.aleph (g j))),hl,hu,hv⟩

end InfinitaryCombinatorics.PCF

/-!
# An escaping family of raw inputs simultaneously visible below a split cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}
/-- The receiver club still has all the unshifted and shifted laws.
The stripe need only be cofinal, never claimed measure one. -/
theorem SplitAtGap.raw_family (hx : SplitAtGap k b G C Q T S g V i)
    (q : RecurrentPrefixTower k μ G E Q T V b) (h : CutRowData k μ G C)
    (a : GapAddresses k b T S g) (hs : T ⊆ C) (hY : (V i).Eventually (· ∈ Y)) :
    ∃ (D : Set (Iio i)) (X : Set (Point δ)) (d : ℕ),
      GapTrace k G C S i D ∧ X ⊆ Q ∩ Iio i ∧ X ⊆ Y ∧ RawCutStripe k G i X d ∧
      Disjoint X (cutSlice C i D) ∧ (∀ j ∈ D, j.val ∈ StrictLimitPoints X) ∧
      ReflectsAt (S ∩ cutSlice C i D) i ∧
      ∀ U, CutLaw (S ∩ cutSlice C i D) i U → GapTerminalReadings k b G Q S g i V U := by
  obtain ⟨ht,hm,hi,L,f,_,hw⟩ := hx
  have hle : omegaStep (omegaStep (k i)) ≤ omegaSquareStep (k i) :=
    le_ciSup (f := fun n : ℕ => omegaStep^[n] (k i)) Cardinal.bddAbove_of_small 2
  have hh : horizontalRow k 0 i < b i :=
    ((Order.succ_le_of_lt (lt_omegaStep _)).trans hle).trans_lt (q.sharp i ht hm)
  have hv := q.table.active i (q.active ht)
  obtain ⟨X,hX,hy,d,p⟩ := h.raw_stripe hi hv.cut hv.value hh hY
  let D := L ∩ {j : Iio i | j.val ∈ StrictLimitPoints X}
  have hd : cutSlice C i D ⊆ cutSlice C i L := by
    rintro j ⟨hc,hj,hL,_⟩
    exact ⟨hc,hj,hL⟩
  have f' : GapTrace k G C S i D :=
    ⟨⟨hi,f.club.inter hi.ne' (p.local_acc hi),fun _ hj => f.read _ (hd hj)⟩,
      fun _ hj => f.saturated _ hj.1⟩
  exact ⟨D,X,d,f',hX,hy,p,p.disjoint f'.toFrozenTrace,fun _ h' => h'.2,
    f'.reflects (a.sub.trans hs),fun _ hU => hw _ (hU.enlarge
      (inter_subset_inter Subset.rfl hd))⟩

end InfinitaryCombinatorics.PCF
