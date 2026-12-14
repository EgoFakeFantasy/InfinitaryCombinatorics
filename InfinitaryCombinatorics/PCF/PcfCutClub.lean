import InfinitaryCombinatorics.PCF.BoundedPcfCuts
import InfinitaryCombinatorics.PCF.PpClubDichotomy

/-!
# Bounded spectra at club many cuts

The local bound used in Gitik–Schindler–Shelah, Sh:805, Theorem 2.6.
Closure is required only for the spectra of the actual bounded pieces,
rather than a simultaneous closure point for pp on *all* lower singulars.
We also give the application when ordinary pseudopower stays below κ.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ ξ κ δ : Cardinal.{u}}
  {k : Point δ → Cardinal.{u}}

/-- Truncate a probe above any fixed lower bound, even one much
larger than the number of its coordinates. -/
theorem PpProbe.above (h : PpProbe a μ) (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #I < a i) (hl : ξ < μ) :
    PpProbe (fun i : {z | ξ < a z} => a i.val) μ := by
  intro hpp γ hγ
  let T := {z | ξ < a z}
  let P := {i : T | γ < a i.val ∧ a i.val < μ}
  apply (onSupport_image_local (Subtype.val : T → I) hr P
    (fun z _ => ((mk_set_le P).trans (mk_set_le T)).trans_lt (hp z.val))).mp
  exact (h hpp _ (max_lt hγ hl)).mono fun z hz =>
    ⟨⟨z,(max_lt_iff.mp hz.1).2⟩,⟨(max_lt_iff.mp hz.1).1,hz.2⟩,rfl⟩

/-- A nonzero limit cut is singular as soon as it lies above the
length of the sequence. -/
theorem ContinuousBelow.singular (h : ContinuousBelow k) (hg : StrictMono k)
    {i : Point δ} (hi : Order.IsSuccLimit i) (hu : ℵ₀ < δ) (hb : δ < k i) :
    (k i).IsSingular :=
  ⟨(hu.trans hb).le,((h.cof_le hg hi (aleph0_pos.trans (hu.trans hb))).trans_lt
    ((mk_ord_toType _).trans_lt hb)).ne⟩

/-- If every bounded piece has all cofinalities < κ, then on a club
each nonzero limit cut is closed under the spectra of its own bounded
subproducts. Indices need not themselves be regular. -/
theorem bounded_pcf_cuts_club (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hκ : δ = κ.ord.cof)
    (hg : StrictMono k) (h : ContinuousBelow k) (ht : ∀ ξ < κ, ∃ i, ξ < k i)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ j τ, OnSupport a {z | a z ≤ k j} τ → τ < κ) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, Order.IsSuccLimit i →
      BoundedPcfCuts (fun z : {z | a z < k i} => a z.val) (k i) := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  let V := {i | Order.IsSuccLimit i ∧
    ¬ BoundedPcfCuts (fun z : {z | a z < k i} => a z.val) (k i)}
  suffices hn : ¬ PcfProject.Stationary V by
    obtain ⟨C,hC,hv⟩ := (not_stationary_iff_exists_club_avoids V).mp hn
    exact ⟨C,hC,fun i hi hl => Classical.byContradiction fun hh => hv i hi ⟨hl,hh⟩⟩
  intro hV
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  let S (j) := {z | a z ≤ k j}
  have step (i : Point δ) : ∃ j, i ∈ V → j < i ∧
      ∃ τ, OnSupport a (S j) τ ∧ k i ≤ τ := by
    by_cases hi : i ∈ V
    · have hn := hi.2
      unfold BoundedPcfCuts at hn
      push Not at hn
      obtain ⟨γ,hγ,τ,hτ,hge⟩ := hn
      obtain ⟨j,hj,hgj⟩ := h i hi.1 _ hγ
      let T := {z | a z < k i}
      let P := {z : T | a z.val ≤ γ}
      refine ⟨j,fun _ => ⟨hj,τ,?_,hge⟩⟩
      have hx := (onSupport_image_local (Subtype.val : T → I) hr P
        (fun z _ => ((mk_set_le P).trans (mk_set_le T)).trans_lt (hp z.val))).mpr hτ
      exact hx.mono (image_subset_iff.mpr fun _ hz => LE.le.trans hz hgj.le)
    exact ⟨i,fun hh => (hi hh).elim⟩
  choose f hf using step
  obtain ⟨β,D,hD,hs,he⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
    hcf (smallInitialSegments_ord_toType_of_isRegular hd) hV (f := f)
    (fun i hi => (hf i hi).1)
  obtain ⟨ν,hν,hle⟩ := completeOn_bounded hr hp isRegular_aleph0
    (ν := κ) (S := S β) (hd.aleph0_le.trans_eq hκ)
    (fun τ hw => hb β τ ((completeOn_aleph0_iff hr).mp hw))
  obtain ⟨u,hu'⟩ := ht _ hν
  obtain ⟨i,hi,hui⟩ := PcfProject.stationary_isCofinal hs u
  obtain ⟨τ,hτ,hge⟩ := (hf i (hD hi)).2
  rw [he hi] at hτ
  exact (hu'.trans_le (hg.monotone hui)).not_ge
    (hge.trans (hle _ ((completeOn_aleph0_iff hr).mpr hτ)))

/-- The pp bound at club many nonzero limit cuts. The threshold
ξ may strictly exceed the length of the given cofinal sequence. -/
theorem pcf_pp_club (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hκ : δ = κ.ord.cof)
    (hg : StrictMono k) (h : ContinuousBelow k) (hk : ∀ j, δ < k j)
    (hbk : ∀ j, k j < κ) (ht : ∀ η < κ, ∃ i, η < k i)
    (hξ : Order.succ δ ≤ ξ) (hx : ξ < κ)
    (hpp : ∀ η, ξ < η → η < κ → η.IsSingular → η.ord.cof ≤ δ → pseudopower η < κ)
    (hI : #I ≤ δ) (hr : ∀ z, (a z).IsRegular) (ha : ∀ z, ξ < a z) :
    ∃ C : Set (Point δ), IsClub C ∧ ∀ i ∈ C, Order.IsSuccLimit i →
      ∀ τ, OnSupport a {z | a z < k i} τ → τ ≤ pseudopower (k i) := by
  have hp (z) : #I < a z := hI.trans_lt ((Order.le_succ δ).trans_lt (hξ.trans_lt (ha z)))
  have hd' := isRegular_succ hd.aleph0_le
  have hc := (gammaClosedBeyond_iff_pp hd' hξ hx).mpr
    (fun η hη hηκ hs hf => hpp η hη hηκ hs (Order.lt_succ_iff.mp hf))
  have hin := hc.inaccessible hd' hξ
  have hb (j τ) (hw : OnSupport a {z | a z ≤ k j} τ) : τ < κ :=
    hin.completeOn_lt hξ (Order.lt_succ_iff.mpr hI) hr (fun z _ => ha z)
      ⟨_,hbk j,fun _ hz => hz⟩ ((completeOn_aleph0_iff hr).mpr hw)
  obtain ⟨C,hC,hcut⟩ := bounded_pcf_cuts_club hd hu hκ hg h ht hr hp hb
  refine ⟨C,hC,fun i hi hl τ hw => ?_⟩
  exact (hcut i hi hl).le_pp (h.singular hg hl hu (hk i)) (fun _ => hr _)
    (fun z => (mk_set_le _).trans_lt (hp z.val)) (fun z => z.property)
    ((possible_restrict_iff hr _).mpr hw)

end InfinitaryCombinatorics.PCF
