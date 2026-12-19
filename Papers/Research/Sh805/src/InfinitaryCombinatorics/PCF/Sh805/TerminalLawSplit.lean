import InfinitaryCombinatorics.PCF.Sh805.PeakJointLaw

/-!
# All tail laws on the same trace read the exact row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
theorem FrozenTrace.canonical (p : FrozenTrace k G C i D) (h : CutRowData k μ G C)
    (hU : CutLaw (cutSlice C i D) i U) (n : ℕ) :
    HasTrueCofinality (frame (horizontalRow k n) U) (length (horizontalRow k n i)) := by
  have hr (j) : (horizontalRow k n j).IsRegular := rowArray_regular h.aleph (j,n)
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed hr hU.ultra
  have hm := h.lower p.uncountable (hU.enlarge fun _ hj => hj.1) n ht
  have ht' := (readout_tcf_iff (fun j => (j,n)) (rowArray_regular h.aleph)
    (PeakReadings.point_size h.aleph h.size) hU.ultra ν).mpr ht
  have hv : ν ≤ horizontalRow k n i := h.system.tcf_le_of_mem
    (hU.ultra.pushforward (fun j => (j,n))) ht'
    (U.eventually_mono hU.sites fun _ hj => p.read _ hj.1 n)
  exact le_antisymm hv hm ▸ ht

/-- A generator containing cofinally many actual pairs in a fixed row
contains the cut pair itself. -/
theorem FrozenTrace.reflect_pair (p : FrozenTrace k G C i D) (h : CutRowData k μ G C)
    (hx : i ∈ StrictLimitPoints {j ∈ cutSlice C i D | (j,n) ∈ G ν}) :
    (i,n) ∈ G ν := by
  obtain ⟨U,hU⟩ := prefix_cut_exists hx
  let r := fun j : Point δ => (j,n)
  have ht := p.canonical h (hU.enlarge fun _ hj => hj.1) n
  rw [← h.system.closed ν]
  refine ⟨U.pushforward r,hU.ultra.pushforward r,?_,?_⟩
  · exact fun hs => ((hU.ultra.pushforward r).small_iff_not_eventually _).mp hs
      (U.eventually_mono hU.sites fun _ hj => hj.1.2)
  exact (readout_tcf_iff r (rowArray_regular h.aleph)
    (PeakReadings.point_size h.aleph h.size) hU.ultra _).mpr ht

end InfinitaryCombinatorics.PCF

/-!
# Synchronizing the full countable incidence vector for each label
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
/-- One threshold works for all rows simultaneously. It can depend on
the tested generator, but not on a row selector or a product ideal. -/
theorem FrozenTrace.synchronize (p : FrozenTrace k G C i D) (h : CutRowData k μ G C)
    (ν : Cardinal.{u}) :
    ∃ t < i, ∀ j ∈ cutSlice C i D, t < j → ∀ n : ℕ, ((j,n) ∈ G ν ↔ (i,n) ∈ G ν) := by
  obtain ⟨⟨z⟩,_⟩ := initial_limit (one_lt_aleph0.trans p.uncountable)
  have one (n : ℕ) : ∃ t : Iio i, ∀ j ∈ cutSlice C i D, t.val < j →
      (j,n) ∈ G ν → (i,n) ∈ G ν := by
    by_cases hx : (i,n) ∈ G ν
    · exact ⟨z,fun _ _ _ _ => hx⟩
    by_contra hn
    apply hx
    apply p.reflect_pair h
    refine ⟨⟨z.val,z.property⟩,fun l hl => ?_⟩
    by_contra hy
    exact hn ⟨⟨l,hl⟩,fun j hj hj' hm =>
      (hy ⟨j,⟨hj,hm⟩,hj',hj.2.choose⟩).elim⟩
  choose t ht using one
  let w (n : ULift.{u} ℕ) := t n.down
  obtain ⟨x,hx⟩ := not_isCofinal_iff.mp (show ¬ IsCofinal (range w) from
    fun h' => p.uncountable.not_ge ((Order.cof_le h').trans (mk_range_le.trans_eq (by simp))))
  refine ⟨x.val,x.property,fun j hj hj' n => ⟨?_,?_⟩⟩
  · have hn : t n < x := hx _ (mem_range_self (f := w) (ULift.up n))
    exact ht n j hj ((show (t n).val < x.val from hn).trans hj')
  exact fun hm => h.system.transitive _ _ hm (p.read j hj n)

end InfinitaryCombinatorics.PCF

/-!
# Arbitrary moving rows on the original proper ideal
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
/-- This is an equivalence on the *same* proper ideal, not just a
cofinality bound or an assertion about possible ultrafilter values. -/
theorem FrozenTrace.transport (p : FrozenTrace k G C i D) (h : CutRowData k μ G C)
    (hI : ∀ z, #I < rowArray k z) (hK : K.IsProper)
    (he : K.Eventually fun l => e l ∈ cutSlice C i D)
    (hco : ∀ t < i, K.Eventually fun l => t < e l) (v : I → ℕ) (τ : Cardinal.{u}) :
    HasTrueCofinality (frame (fun l => horizontalRow k (v l) (e l)) K) (length τ) ↔
      HasTrueCofinality (frame (fun l => horizontalRow k (v l) i) K) (length τ) := by
  have heq (ν : Cardinal.{u}) : K.Eventually fun l =>
      ((e l,v l) ∈ G ν ↔ (i,v l) ∈ G ν) := by
    obtain ⟨t,ht,hm⟩ := p.synchronize h ν
    exact K.eventually_mono (K.eventually_and he (hco t ht)) fun l hl =>
      hm _ hl.1 hl.2 (v l)
  have ht := h.system.readout_transport (τ := τ) (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) hI hI hK (fun l => l) (fun l => (e l,v l))
    (fun l => (i,v l)) heq
  rw [Ideal.pushforward_id] at ht
  exact ht

end InfinitaryCombinatorics.PCF

/-!
# Low terminal and high relayed values from one and the same outer law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
/-- The two readings keep the actual outer law. The joined reading
uses the original relay table and the original terminal factors. -/
structure TerminalLawPair (k b : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (Q : Set (Point δ)) (i : Point δ)
    (V : Point δ → Ideal (Point δ)) (U : Ideal (Point δ)) : Prop where
  pure : ∀ n, HasTrueCofinality (frame (horizontalRow k n) U) (length (horizontalRow k n i))
  peak : HasTrueCofinality (frame b U) (length (b i))
  law : CutLaw Q i (U.fubini V)
  lifted : HasTrueCofinality (frame (horizontalRow k 0) (U.fubini V)) (length (b i))
  present : U.Eventually fun j => (j,0) ∈ G (horizontalRow k 0 i)
  absent : (U.fubini V).Eventually fun j => (j,0) ∉ G (horizontalRow k 0 i)

theorem FrozenTrace.pair (p : FrozenTrace k G C i D) (h : CutRowData k μ G C)
    (q : RecurrentPrefixTower k μ G E Q T V b) (hq : Q ⊆ E)
    (hm : horizontalRow k 0 i < b i) (ht : S ⊆ T) (hs : S ⊆ cutSlice C i D)
    (hU : CutLaw S i U) : TerminalLawPair k b G Q i V U := by
  have hv := q.tail h.aleph h.size h.system hq ht hU
  have hw := q.table.join (hU.enlarge (ht.trans q.active))
  have hb := fubini_tcf (a := horizontalRow k 0) (fun j => rowArray_regular h.aleph (j,0))
    (fun j => (h.size j).trans (base_lt_horizontalRow k 0 j))
    V q.table.ultra q.table.value hU.ultra hv
  refine ⟨p.canonical h (hU.enlarge hs),hv,hw,hb,
    U.eventually_mono hU.sites (fun j hj => p.read j (hs hj.1) 0),?_⟩
  exact (hw.ultra.eventually_or_eventually_not _).resolve_left fun he =>
    hm.not_ge (terminal_le_of_mem h.aleph h.size h.system hw.ultra hb he)

end InfinitaryCombinatorics.PCF

/-!
# A nonvacuous split at a genuinely omitted uncountable cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
theorem FrozenTrace.on_reflection (p : FrozenTrace k G C i D)
    (ht : ReflectsAt T i) (hs : T ⊆ C) :
    ReflectsAt (T ∩ cutSlice C i D) i := by
  apply stationary_mono _ (stationary_inter_isClub p.uncountable.ne' ht p.club)
  exact fun j hj => ⟨hj.1,hs hj.1,j.property,hj.2⟩

/-- Even though the terminal maximum is omitted, every tail law on
one stationary trace reads the expected unshifted values. The very same
laws, joined to the prescribed table, all read the omitted value. -/
theorem RecurrentPrefixTower.terminal_law_split (q : RecurrentPrefixTower k μ G E Q T V b)
    (h : CutRowData k μ G C) (hq : Q ⊆ E) (hs : T ⊆ C)
    (hi : ℵ₀ < Order.cof (Iio i)) (ht : ReflectsAt T i)
    (hm : b i ∉ range (horizontalRow k 0)) :
    ∃ D : Set (Iio i), FrozenTrace k G C i D ∧ ReflectsAt (T ∩ cutSlice C i D) i ∧
      ∀ U, CutLaw (T ∩ cutSlice C i D) i U → TerminalLawPair k b G Q i V U := by
  obtain ⟨D,p⟩ := h.local_club hi
  have hiT := ht.mem_club (one_lt_aleph0.trans hi) q.club Subset.rfl
  have hle : omegaStep (omegaStep (k i)) ≤ omegaSquareStep (k i) :=
    le_ciSup (f := fun n : ℕ => omegaStep^[n] (k i)) Cardinal.bddAbove_of_small 2
  have hu : horizontalRow k 0 i < b i :=
    ((Order.succ_le_of_lt (lt_omegaStep _)).trans hle).trans_lt (q.sharp i hiT hm)
  exact ⟨D,p,p.on_reflection ht hs,fun _ hU =>
    p.pair h q hq hu inter_subset_left inter_subset_right hU⟩

end InfinitaryCombinatorics.PCF
