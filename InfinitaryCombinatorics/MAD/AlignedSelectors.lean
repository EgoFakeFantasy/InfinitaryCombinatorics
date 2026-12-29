import InfinitaryCombinatorics.MAD.DepthAlignment
import InfinitaryCombinatorics.MAD.SelectorTree
import InfinitaryCombinatorics.MAD.SelectorExceptions
import InfinitaryCombinatorics.MAD.CantorAvoidance

/-!
# Sparse paths with positive selections on every large set

First align the actual tree depths for all unbounded-width members.
The free ultrafilter on the resulting gaps is transported to levels
and then to the original block indices. Bounded-width hits and old
traces can now be discarded using the same ultrafilter.
-/

namespace InfinitaryCombinatorics.MADTheory.SelectorTree
open Set Filter SetIdeal Invariants Cardinal SelectorExceptions

variable {C : FinSequence ℕ} {U A : Set (Set ℕ)} (T : SelectorTree C U)

/-- A gap contains no new ones between its left split and its right endpoint. -/
theorem ones_gap {l : ℕ → ℕ} (mono : StrictMono l) {x : ℕ → Bool}
    (sparse : {j | x j = true} ⊆ range l) (i : ℕ) :
    ones x (l (i+1)) = ones x (l i + 1) := by
  ext j
  rw [mem_ones,mem_ones]
  constructor
  · rintro ⟨lt,h⟩
    obtain ⟨m,rfl⟩ := sparse h
    exact ⟨Nat.lt_succ_of_le (mono.monotone (Nat.le_of_lt_succ (mono.lt_iff_lt.mp lt))),h⟩
  exact fun h => ⟨lt_of_lt_of_le h.1 (mono (Nat.lt_succ_self i)),h.2⟩

/-- Width on a selected level is bounded by the width on the original block. -/
theorem wide_lt_of_blocks {I : Set ℕ} (inside : ∀ k, T.n k ∈ I)
    (few : #{b ∈ A | ¬ ∃ r : ℕ, ∀ n ∈ I, (b ∩ C.block n).encard ≤ r} < dominatingNumber) :
    #{b ∈ A | Positive (blockWidth T.points) b} < dominatingNumber := by
  refine (mk_le_mk_of_subset ?_).trans_lt few
  rintro b ⟨hb,pos⟩
  refine ⟨hb,?_⟩
  rintro ⟨r,bound⟩
  exact pos ⟨r,fun k =>
    (encard_le_encard (inter_subset_inter Subset.rfl (T.points_subset k))).trans
      (bound _ (inside k))⟩

theorem select_injective (x : ℕ → Bool) : Function.Injective (T.select x) := by
  intro k j eq
  by_contra ne
  have h := T.select_block x k
  rw [eq] at h
  exact disjoint_left.mp (C.disjoint _ _ (T.mono.injective.ne ne)) h (T.select_block x j)

/-- A single level ultrafilter avoids the wide members on every
infinite input whose ones occur at the prescribed split positions. -/
theorem align (inc : U ⊆ A) (ha : ADFamily A)
    (wide : #{b ∈ A | Positive (blockWidth T.points) b} < dominatingNumber) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∃ q : FreeUltra,
      ∀ x : ℕ → Bool, {j | x j = true}.Infinite → {j | x j = true} ⊆ range l →
        ∀ b ∈ A, Positive (blockWidth T.points) b → T.select x ⁻¹' b ∉ q.val := by
  let G := {b ∈ A | Positive (blockWidth T.points) b}
  choose h good using fun (b : G) j => T.depth_bound inc ha b.property.1 j
  obtain ⟨l,mono,r,gaps⟩ := DepthAlignment.exists_free h wide
  let k (i : ℕ) := l (i+1)
  have km : StrictMono k := fun _ _ lt => mono (Nat.succ_lt_succ lt)
  let q : FreeUltra := ⟨Ultrafilter.map k r.val,km.tendsto_atTop.mono_left r.property⟩
  refine ⟨l,mono,q,?_⟩
  intro x inf sparse b hb pos hit
  have large : ∀ᶠ i in (r.val : Filter ℕ), T.select x (k i) ∈ b :=
    Ultrafilter.mem_map.mp hit
  have gap : ∀ᶠ i in (r.val : Filter ℕ), h ⟨b,hb,pos⟩ (l i + 1) ≤ k i :=
    gaps ⟨b,hb,pos⟩
  have away := (km.tendsto_atTop.eventually
    (T.eventually_center_ne inf b)).filter_mono r.property
  obtain ⟨i,⟨mem,le⟩,ne⟩ := ((large.and gap).and away).exists
  have sub : ones x (k i) ⊆ Finset.range (l i + 1) := by
    rw [show k i = l (i+1) from rfl,ones_gap mono sparse]
    exact ones_subset x _
  have dis := good ⟨b,hb,pos⟩ (l i + 1) (k i) le _ sub ne
  exact disjoint_left.mp dis (T.select_block x (k i)) ⟨T.select_center x (k i),mem⟩

/-- Choose the copy and the ultrafilter before applying the cardinal
bound on active traces. All further copies can use this same p. -/
theorem selector_exceptions (inc : U ⊆ A) (ha : ADFamily A)
    (wide : #{b ∈ A | Positive (blockWidth T.points) b} < dominatingNumber) :
    ∃ (d : (ℕ → Bool) → ℕ → Bool) (p : FreeUltra),
      Continuous d ∧ Function.Injective d ∧ (∀ x, d x ∈ FiniteOnes ↔ x ∈ FiniteOnes) ∧
      range T.n ∈ p.val ∧ (#{b ∈ A | R0.trace C b ∈ p.val} < 𝔠 →
        ∃ E : Set (ℕ → Bool), #E < 𝔠 ∧ ∀ x, x ∉ FiniteOnes → x ∉ E →
          (∀ b ∈ A, T.n '' (T.select (d x) ⁻¹' b) ∉ p.val) ∧
          ∀ H ∈ p.val, ¬ InIdeal A (T.select (d x) '' (T.n ⁻¹' H))) := by
  obtain ⟨l,mono,q,avoid⟩ := T.align inc ha wide
  obtain ⟨d,cont,inj,supp,finite⟩ := cantor_copy_on mono.injective
  let p : FreeUltra := ⟨Ultrafilter.map T.n q.val,T.mono.tendsto_atTop.mono_left q.property⟩
  have ran : range T.n ∈ p.val := Ultrafilter.mem_map.mpr
    (show T.n ⁻¹' range T.n ∈ q.val by rw [preimage_range]; exact univ_mem)
  refine ⟨d,p,cont,inj,finite,ran,?_⟩
  intro small
  let s (x : ℕ → Bool) := T.select (d x)
  let B := {b ∈ A | R0.trace C b ∈ p.val}
  have active (b) (hb : b ∈ A) (x) (h : s x ⁻¹' b ∈ q.val) : b ∈ B :=
    ⟨hb,Ultrafilter.mem_map.mpr (mem_of_superset (f := (q.val : Filter ℕ)) h
      (fun k hk => ⟨s x k,hk,T.select_block (d x) k⟩))⟩
  have few := bounded_hits_lt (s := s) (P := T.points) (p := q)
    (fun x => T.select_mem (d x)) (fun _ _ ne => T.eventually_ne (inj.ne ne)) active small
  refine ⟨_,few,?_⟩
  intro x inf clean
  have sparse : {j | d x j = true} ⊆ range l := by
    rw [supp]
    exact image_subset_range _ _
  have many : {j | d x j = true}.Infinite := fun h => inf ((finite x).mp h)
  have miss (b) (hb : b ∈ A) (hit : s x ⁻¹' b ∈ q.val) : False :=
    clean ⟨b,hb,not_not.mp (fun pos => avoid _ many sparse b hb pos hit),hit⟩
  constructor
  · intro b hb hit
    have h := Ultrafilter.mem_map.mp hit
    rw [T.mono.injective.preimage_image] at h
    exact miss b hb h
  intro H hH
  exact (not_inIdeal_iff (p := q) (T.select_injective (d x))).mpr miss _
    (Ultrafilter.mem_map.mp hH)

end InfinitaryCombinatorics.MADTheory.SelectorTree
