import InfinitaryCombinatorics.MAD.WeightedIntervals
import InfinitaryCombinatorics.MAD.WideRows
import InfinitaryCombinatorics.MAD.PositiveNetTraces
import Mathlib.Data.Nat.Nth

/-!
# Ordinary convergence on a set of positive weighted width

Place each row inside its block by an arbitrary injection. The selected
finite packets may overlap between different rows. Their union is an
ordinary convergent restriction and defeats every common width bound.
On consecutive blocks this recovers the original row condition exactly.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set SetIdeal Filter Topology

variable {X : Type*} [TopologicalSpace X] {J : SetIdeal ℕ} {Y : Set ℕ}
    {C : ℕ → Set ℕ} {h l : ℕ → ℕ}

/-- Enumerating the positive domain in increasing order gives ordinary
subsequence convergence, with that same domain as the range. -/
theorem convergesInside_iff_subsequence (hj : Admissible J) {u : ℕ → X} {x : X} :
    ConvergesInside J u Y x ↔ ∃ e : ℕ → ℕ, StrictMono e ∧ range e ⊆ Y ∧
      Positive J (range e) ∧ Tendsto (u ∘ e) atTop (𝓝 x) := by
  constructor
  · rintro ⟨Z,sub,pos,conv⟩
    have inf : Z.Infinite := fun small => pos (hj.finite_small small)
    let e := Nat.nth (· ∈ Z)
    have mono : StrictMono e := Nat.nth_strictMono (p := (· ∈ Z)) inf
    have eq : range e = Z := Nat.range_nth_of_infinite (p := (· ∈ Z)) inf
    refine ⟨e,mono,eq.subset.trans sub,by rw [eq]; exact pos,tendsto_def.mpr ?_⟩
    intro V hv
    obtain ⟨b,hb⟩ := (conv V hv).bddAbove
    apply (mono.tendsto_atTop.eventually (eventually_gt_atTop b)).mono
    intro i hi
    exact of_not_not fun miss => hi.not_ge (hb ⟨eq.subset (mem_range_self i),miss⟩)
  rintro ⟨e,_,sub,pos,lim⟩
  refine ⟨range e,sub,pos,fun V hv => ?_⟩
  obtain ⟨b,hb⟩ := mem_atTop_sets.mp (tendsto_def.mp lim V hv)
  apply ((finite_Iio b).image e).subset
  rintro _ ⟨⟨n,rfl⟩,miss⟩
  exact ⟨n,lt_of_not_ge (fun le => miss (hb n le)),rfl⟩

theorem WideRowLimit.converges_weighted {w : ℕ → ℕ → ℕ} {u : ℕ → X}
    (rows : WideRowLimit h l (fun n j => u (w n j)))
    (into : ∀ n, MapsTo (w n) (Iio (l n)) (Y ∩ C n))
    (one : ∀ n, InjOn (w n) (Iio (l n))) :
    ∃ x, ConvergesInside (weightedWidth C h) u Y x := by
  obtain ⟨D,H,x,inf,sub,wide,conv⟩ := rows
  let p (n : ℕ) := (H n).image (w n)
  let Z := ⋃ n ∈ D, (p n : Set ℕ)
  have inc (n) (hn : n ∈ D) : (H n : Set ℕ) ⊆ Iio (l n) := fun j hj => sub n hn j hj
  have inside (n) (hn : n ∈ D) : (p n : Set ℕ) ⊆ Y ∩ C n := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact into n (inc n hn hj)
  refine ⟨x,Z,?_,?_,?_⟩
  · intro i hi
    obtain ⟨n,hn,mem⟩ := mem_iUnion₂.mp hi
    exact (inside n hn mem).1
  · rintro ⟨r,bound⟩
    obtain ⟨b,hb⟩ := wide r
    obtain ⟨n,hn,lt⟩ := inf.exists_gt b
    have maps : MapsTo (w n) (H n : Set ℕ) (Z ∩ C n) := by
      intro j hj
      have mem : w n j ∈ p n := Finset.mem_image.mpr ⟨j,hj,rfl⟩
      exact ⟨mem_iUnion₂.mpr ⟨n,hn,mem⟩,(inside n hn mem).2⟩
    have le := (encard_le_encard_of_injOn maps ((one n).mono (inc n hn))).trans (bound n)
    rw [encard_coe_eq_coe_finsetCard,Nat.cast_le] at le
    exact (hb n hn lt.le).not_ge le
  refine packet_union_converges (S := D) (p := p) ?_
  intro V hv
  obtain ⟨b,hb⟩ := conv V hv
  refine ⟨b,fun n hn le i hi => ?_⟩
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  exact hb n hn le j hj

/-- There is no requirement on intersections of different blocks.
Only the number of available points in Y on each block matters. -/
theorem weighted_convergence_of_rows
    (rows : ∀ v : ℕ → ℕ → X, WideRowLimit h l v)
    (room : ∀ n, (l n : ENat) ≤ (Y ∩ C n).encard) (u : ℕ → X) :
    ∃ x, ConvergesInside (weightedWidth C h) u Y x := by
  have cap (n) : (Iio (l n)).encard ≤ (Y ∩ C n).encard := by
    rw [← (finite_Iio _).cast_ncard_eq,ncard_Iio_nat]
    exact room n
  choose w into inj using fun n => (finite_Iio (l n)).exists_injOn_of_encard_le (cap n)
  exact (rows (fun n j => u (w n j))).converges_weighted (u := u) (w := w) into inj

/-- For a prescribed positive length sequence, one consecutive partition
already tests the full row condition. -/
theorem wideRows_iff_weighted_rowBlocks (pos : ∀ n, 0 < h n) (len : ∀ n, 0 < l n) :
    (∀ v : ℕ → ℕ → X, WideRowLimit h l v) ↔
      ∀ u : ℕ → X, ∃ x, ConvergesInside (weightedWidth (rowBlocks l) h) u univ x := by
  constructor
  · intro rows u
    exact weighted_convergence_of_rows rows (fun n => by rw [univ_inter,rowBlocks_encard]) u
  intro test v
  obtain ⟨u,eq⟩ := flatten_rows (rowCut_strict len) (rowCut_zero l) v
  obtain ⟨x,Y,_,large,conv⟩ := test u
  have hits := (weightedWidth.positive_iff_often (rowBlocks_finite l) pos Y).mp large
  simpa only [rowCut_length] using
    wideRowLimit_of_intervals (u := v) (rowCut_strict len) hits eq conv

end InfinitaryCombinatorics.MADTheory
