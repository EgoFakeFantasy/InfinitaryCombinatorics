import InfinitaryCombinatorics.PCF.Sh805.RepeatedCutDichotomy

/-!
# Successor blocks up to the square threshold
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}

theorem NormalHeight.blocks (n : ℕ) :
    NormalHeight (fun x : Cardinal.{u} => omegaStep^[n] x) := by
  induction n with
  | zero => exact NormalHeight.base
  | succ n ih =>
    simpa only [Function.iterate_succ_apply'] using ih.block

theorem NormalHeight.square : NormalHeight (omegaSquareStep.{u}) :=
  NormalHeight.sup (D := fun n x => omegaStep^[n] x) NormalHeight.blocks

end InfinitaryCombinatorics.PCF

/-!
# An actual reflected law at a tower cut
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}
/-- Keep the law on the full original index type. Its pushforward
contains every tail below the same cut and has the indicated upper
bound. The chosen subset need not contain a club. -/
theorem RecurrentPrefixTower.reflected_law (h : RecurrentPrefixTower k μ G E Q T V b)
    (hF : NormalHeight F) (hu : ℵ₀ < δ) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : ℵ₀ < Order.cof (Iio i)) (hs : S ⊆ T) (href : ReflectsAt S i)
    (hcap : ∀ j ∈ S, b j ≤ F (k j)) :
    ∃ U, CutLaw S i U ∧ ∃ ν, ν ≤ F (k i) ∧
      HasTrueCofinality (frame b U) (length ν) := by
  have hk (j) : δ < k j := (mk_ord_toType _).symm.trans_lt (hp j)
  have hb := h.table.progressive (fun j => (hu.trans (hk j)).le) hp
  have hi' := one_lt_aleph0.trans hi
  have ht := href.mem_club hi' h.club hs
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) (initial_acc hi' (stationary_isCofinal href)))
  let κ := Order.cof (Iio i)
  have hlt : κ < #(Point δ) :=
    (Order.cof_le_cardinalMk _).trans_lt ((initial_small _).trans_eq (mk_ord_toType _).symm)
  obtain ⟨hr,w,hw⟩ := normal_path_to_cut (κ := κ) (i := i) rfl hi
  have he (ρ) (hρ : ρ < k i) : ∃ t, ∀ u ≥ t, ρ < k (w u) := by
    obtain ⟨j,hj,hj'⟩ := hc i hlim _ hρ
    obtain ⟨t,ht'⟩ := hw.cofinal _ hj
    exact ⟨t,fun u hu' => hj'.trans (hg (ht'.trans_le (hw.normal.strictMono.monotone hu')))⟩
  obtain ⟨W,hW,hwS,hle,ν,hν,hbν,hval⟩ := hF.stationary (S := w ⁻¹' S) hr hi (hlt.trans (hp i))
    (hc.singular hg hlim hu (hk i)) (fun t => hg (hw.lt t)) (hw.pull_base hg hc)
    he (b := fun t => b (w t)) (fun t => (hb _).1) (fun t => hlt.trans (hb _).2)
    (fun t ht' => ⟨h.over _ (hs ht'),h.interleaved _ (hs ht') _ ht (hw.lt t),hcap _ ht'⟩)
    (hw.reflected hr href)
  refine ⟨W.pushforward w,⟨hW.pushforward w,?_,?_⟩,ν,hbν,?_⟩
  · exact W.eventually_mono hwS (fun t ht' => ⟨ht',hw.lt t⟩)
  · intro j hj
    obtain ⟨t,ht'⟩ := hw.cofinal j hj
    have hh : (pointNS hr hi).Eventually fun u => t ≤ u :=
      (pointNS_normal hr hi).2 {u | ¬ t ≤ u} ⟨_,PcfProject.isClub_Ici t,fun _ hle' hn => hn hle'⟩
    exact W.eventually_mono (hle _ hh)
      (fun _ h' => ht'.trans_le (hw.normal.strictMono.monotone h'))
  exact tcf_pushforward_of_small_fibres w (fun _ => rfl) (fun j => (hb j).1)
    (fun j => (mk_subtype_le (fun t => w t = j)).trans_lt
      ((mk_ord_toType _).trans_lt (hlt.trans (hb j).2))) hW.1 hν hval

end InfinitaryCombinatorics.PCF

/-!
# Compare a normal witness to the original bounded-ideal recursion
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}
theorem RecurrentPrefixTower.reflected_bound (h : RecurrentPrefixTower k μ G E Q T V b)
    (hF : NormalHeight F) (hu : ℵ₀ < δ) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : ℵ₀ < Order.cof (Iio i)) (hs : S ⊆ T) (href : ReflectsAt S i)
    (hcap : ∀ j ∈ S, b j ≤ F (k j)) : b i ≤ F (k i) := by
  obtain ⟨U,hU,ν,hbν,hval⟩ := h.reflected_law hF hu hp hg hc hi hs href hcap
  have hlim := initial_acc (one_lt_aleph0.trans hi) (stationary_isCofinal href)
  have hle : (cutWindow (S ∩ Iio i) i hlim.1).Le U := by
    rintro P ⟨t,ht,hP⟩
    exact U.subset_small (U.eventually_and hU.sites (hU.finalSeg t ht)) fun j hj h' =>
      hP j h'.1 h'.2 hj
  have hk (j) : δ < k j := (mk_ord_toType _).symm.trans_lt (hp j)
  have hb := h.table.progressive (fun j => (hu.trans (hk j)).le) hp
  obtain ⟨s⟩ := strict_scale_of_tcf (fun j => (hb j).1) (h.restrict hs hlim) (hb i).1
  have ht := tcf_of_scale b (hb i).1 ((s.withLargerIdeal _ hle).toScale hU.ultra.1)
  exact (unique_tcf _ ht hval).trans_le hbν

/-- If the envelope fails at a cut of uncountable cofinality, it
fails on the whole tower trace of a club below that very cut. -/
theorem RecurrentPrefixTower.reflects_above (h : RecurrentPrefixTower k μ G E Q T V b)
    (hF : NormalHeight F) (hu : ℵ₀ < δ) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : ℵ₀ < Order.cof (Iio i)) (hover : F (k i) < b i) :
    ∃ D : Set (Iio i), IsClub D ∧ ∀ j ∈ D, j.val ∈ T → F (k j.val) < b j.val := by
  have no : ¬ ReflectsAt {j ∈ T | b j ≤ F (k j)} i := fun hr =>
    hover.not_ge (h.reflected_bound (S := {j ∈ T | b j ≤ F (k j)})
      hF hu hp hg hc hi (fun _ h' => h'.1) hr (fun _ h' => h'.2))
  obtain ⟨D,hD,hnot⟩ := (not_stationary_iff_exists_club_avoids _).mp no
  exact ⟨D,hD,fun j hj ht => lt_of_not_ge fun hl => hnot j hj ⟨ht,hl⟩⟩

end InfinitaryCombinatorics.PCF

/-!
# Missing tower labels force local clubs of large prefix maxima
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {S T E Q : Set (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {V : Point δ → Ideal (Point δ)}
  {F : Cardinal.{u} → Cardinal.{u}} {w : Point κ → Point δ}
/-- An omission at a cut of uncountable cofinality is never a
reflection point of the tower sites of height at most ω². In
particular all genuine self-addresses are excluded at once. -/
theorem RecurrentPrefixTower.missed_reflection (h : RecurrentPrefixTower k μ G E Q T V b)
    (hu : ℵ₀ < δ) (hp : ∀ j, #(Point δ) < k j)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : ℵ₀ < Order.cof (Iio i)) (ht : i ∈ T) (hm : b i ∉ range (horizontalRow k 0)) :
    ∃ D : Set (Iio i), IsClub D ∧ ∀ j ∈ D, j.val ∈ T →
      omegaSquareStep (k j.val) < b j.val ∧ horizontalRow k 0 j.val < b j.val := by
  obtain ⟨D,hD,hhi⟩ := h.reflects_above NormalHeight.square hu hp hg hc hi (h.sharp _ ht hm)
  refine ⟨D,hD,fun j hj ht' => ⟨hhi j hj ht',?_⟩⟩
  have hle : omegaStep (omegaStep (k j.val)) ≤ omegaSquareStep (k j.val) :=
    le_ciSup (f := fun n : ℕ => omegaStep^[n] (k j.val)) Cardinal.bddAbove_of_small 2
  exact ((Order.succ_le_of_lt (lt_omegaStep _)).trans hle).trans_lt (hhi j hj ht')

end InfinitaryCombinatorics.PCF
