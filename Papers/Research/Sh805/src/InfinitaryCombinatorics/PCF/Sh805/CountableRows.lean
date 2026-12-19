import InfinitaryCombinatorics.PCF.Sh805.LocalRows

/-!
# Reflecting simultaneous row jumps to countable cofinality

Only one stationary set is restricted by clubs. The conclusion does
not require intersections of arbitrary stationary sets.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section RawCutStripe

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}

/-- On X all late original positive rows and the terminal row avoid
every local row test of i. Each retained pair stays inside the
generator of its own terminal coordinate. -/
structure RawCutStripe (k : Point δ → Cardinal.{u}) (G : Cardinal.{u} → Set (Point δ × ℕ))
    (i : Point δ) (X : Set (Point δ)) (d : ℕ) : Prop where
  accumulates : i ∈ StrictLimitPoints X
  terminal : ∀ l ∈ X, ∀ n, (l,0) ∉ G (horizontalRow k n i)
  positive : ∀ l ∈ X, ∀ m ≥ d, (l,m+1) ∈ G (horizontalRow k 0 l) ∧
    ∀ n, (l,m+1) ∉ G (horizontalRow k n i)

theorem RawCutStripe.pairs (p : RawCutStripe k G i X d) (h : CutRowData k μ G C)
    (hx : l ∈ X) (hv : m = 0 ∨ d < m) :
    (l,m) ∈ G (horizontalRow k 0 l) ∧ ∀ n, (l,m) ∉ G (horizontalRow k n i) := by
  cases m with
  | zero =>
    exact ⟨(h.system.generates _).fiber (rowArray_regular h.aleph)
      (rowArray_progressive h.aleph h.size) rfl,p.terminal _ hx⟩
  | succ m =>
    exact p.positive l hx m (Nat.le_of_lt_succ
      (hv.resolve_left (Nat.succ_ne_zero _)))

end RawCutStripe

section RawCutSource

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}

/-- We do not assert that X belongs to U. The output is cofinal, and
can be placed inside any one preassigned U-large set. -/
theorem CutRowData.raw_stripe (h : CutRowData k μ G C) (hi : ℵ₀ < Order.cof (Iio i))
    (hU : CutLaw S i U) (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hh : horizontalRow k 0 i < τ) (hY : U.Eventually (· ∈ Y)) :
    ∃ X ⊆ S ∩ Iio i, X ⊆ Y ∧ ∃ d, RawCutStripe k G i X d := by
  obtain ⟨P,hle,hP⟩ := h.cut_test i
  have hm : U.Eventually fun l => ∀ γ ∈ P, (l,0) ∉ G γ := by
    refine finite_site_tests (P₁ := fun γ l => (l,0) ∉ G γ) ?_
    intro γ hγ
    exact (hU.ultra.eventually_or_eventually_not _).resolve_left fun hv =>
      ((hle γ hγ).trans_lt hh).not_ge
        (terminal_le_of_mem h.aleph h.size h.system hU.ultra ht hv)
  have he : U.Eventually fun l => ∃ d, ∀ m ≥ d, l ∈ Y ∧ (∀ γ ∈ P, (l,0) ∉ G γ) ∧
      (l,m+1) ∈ G (horizontalRow k 0 l) ∧ ∀ γ ∈ P, (l,m+1) ∉ G γ := by
    apply U.eventually_mono (U.eventually_and hY hm)
    rintro l ⟨hl,hg⟩
    obtain ⟨a,ha⟩ := missing_screen_tail h.aleph h.vertical h.system hg 0
    obtain ⟨z,hz⟩ := omegaStep_tail (h.aleph l) (rowArray_regular h.aleph)
      (rowArray_progressive h.aleph h.size) (h.vertical l)
      (r := fun n => (l,n+1)) (fun _ => rfl) (h.system.generates _)
    exact ⟨max a z,fun m h' => ⟨hl,hg,hz m ((le_max_right _ _).trans h'),
      (ha m ((le_max_left _ _).trans h')).2⟩⟩
  obtain ⟨X,hs,hx,d,hd⟩ := hU.bound_fibre hU.strict_limit.1 hi.ne' he
  refine ⟨X,hs,fun l hl => (hd d le_rfl l hl).1,d,hx,?_,?_⟩
  · intro l hl n
    obtain ⟨γ,hγ,hsub⟩ := hP n
    exact fun hl' => (hd d le_rfl l hl).2.1 γ hγ (hsub hl')
  intro l hl m hdm
  refine ⟨(hd m hdm l hl).2.2.1,fun n hl' => ?_⟩
  obtain ⟨γ,hγ,hsub⟩ := hP n
  exact (hd m hdm l hl).2.2.2 γ hγ (hsub hl')

end RawCutSource

section RawArrayFloor

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}

/-- The first-coordinate marginal goes up to j from below, and
each pair on the given large set belongs to the retained stripe. -/
structure StripeLaw (X : Set (Point δ)) (d : ℕ) (j : Point δ)
    (K : Ideal I) (r : I → Point δ × ℕ) : Prop where
  proper : K.IsProper
  sites : K.Eventually fun l => (r l).1 ∈ X ∧ (r l).1 < j ∧ ((r l).2 = 0 ∨ d < (r l).2)
  cofinal : ∀ z < j, K.Eventually fun l => z < (r l).1

theorem CutLaw.stripe (hU : CutLaw X j U) {v : Point δ → ℕ}
    (hv : ∀ l ∈ X, v l = 0 ∨ d < v l) : StripeLaw X d j U (fun l => (l,v l)) :=
  ⟨hU.ultra.1,U.eventually_mono hU.sites fun l hl => ⟨hl.1,hl.2,hv l hl.1⟩,hU.finalSeg⟩

theorem StripeLaw.lower (p : StripeLaw X d j K r) (h : CutRowData k μ G C)
    (hI : ∀ z, #I < rowArray k z) (hx : j ∈ StrictLimitPoints X)
    (ht : HasTrueCofinality (frame (rowArray k ∘ r) K) (length ν)) :
    k j < ν := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hx)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large j)
  have hr (l) : ((rowArray k ∘ r) l).IsRegular := rowArray_regular h.aleph _
  have hn := true_length_regular hr p.proper ht
  refine lt_of_le_of_ne (le_of_not_gt ?_) (fun heq => hs.not_isRegular (heq.symm ▸ hn))
  intro hy
  obtain ⟨t,ht',hle⟩ := h.continuous j hl _ hy
  obtain ⟨W,hw,he⟩ := exists_ultrafilterDual_ideal_extending _ p.proper
  have hv := h.system.readout_extend (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) hI p.proper hw.1 he r ht
  have ha : OnSupport (rowArray k ∘ r) {l | t < (r l).1} ν :=
    ⟨W,hw,fun hh => (hw.small_iff_not_eventually _).mp hh (he _ (p.cofinal _ ht')),hv⟩
  obtain ⟨l,hl',hb⟩ := ha.lower hr
  exact hb.not_gt (hle.trans ((h.strict hl').trans
    (base_lt_horizontalRow k (r l).2 (r l).1)))

end RawArrayFloor

section RawCutBounds

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}

/-- Include i itself separately: the local club lives strictly below i. -/
def StripeStation (C : Set (Point δ)) (i : Point δ) (D : Set (Iio i)) (j : Point δ) : Prop :=
  j = i ∨ j ∈ cutSlice C i D

theorem FrozenTrace.propagate (f : FrozenTrace k G C i D) (h : CutRowData k μ G C)
    (hj : StripeStation C i D j) (n : ℕ) : G (horizontalRow k n j) ⊆ G (horizontalRow k n i) := by
  rcases hj with rfl|hh
  · exact Subset.rfl
  exact h.system.transitive _ (j,n) (f.read j hh n)

theorem RawCutStripe.above (p : RawCutStripe k G i X d) (h : CutRowData k μ G C)
    (f : FrozenTrace k G C i D) (hj : StripeStation C i D j)
    (hI : ∀ z, #I < rowArray k z) (hx : j ∈ StrictLimitPoints X)
    (w : StripeLaw X d j K r) (ht : HasTrueCofinality (frame (rowArray k ∘ r) K) (length ν)) :
    horizontalRow k 0 j < ν := by
  by_contra! hn
  have hr := true_length_regular (fun l => rowArray_regular h.aleph (r l)) w.proper ht
  obtain ⟨m,hm⟩ := h.middle_row hr (w.lower h hI hx ht) hn
  have hu := ((h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) hI w.proper r).mp ht).1
  rw [hm] at hu
  apply w.proper.not_eventually_of_forall_not _ (K.eventually_and w.sites hu)
  intro l hl
  exact (p.pairs h hl.1.1 hl.1.2.2).2 m (f.propagate h hj m hl.2)

end RawCutBounds

section RawCutAccumulation

variable {δ μ τ ν κ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {D : Set (Iio i)} {I : Type u} {K : Ideal I} {e : I → Point δ} {v : I → ℕ}
  {F : Cardinal.{u} → Cardinal.{u}}
  {A H : Set (Point δ)} {g : Point δ → Point δ} {w : Point κ → Point δ}
  {d : ℕ} {X Y : Set (Point δ)} {l : Point δ} {r : I → Point δ × ℕ}

/-- No stationarity of X is assumed. Its accumulation points are
taken in the original order, and then restricted to the cut. -/
theorem RawCutStripe.local_acc (p : RawCutStripe k G i X d)
    (hi : ℵ₀ < Order.cof (Iio i)) :
    IsClub {j : Iio i | j.val ∈ StrictLimitPoints X} := by
  obtain ⟨hne,hmax⟩ := initial_limit (one_lt_aleph0.trans hi)
  letI := hne
  letI := hmax
  have hco : IsCofinal {j : Iio i | j.val ∈ X} := by
    intro j
    obtain ⟨z,hz,hj,hl⟩ := p.accumulates.2 _ j.property
    exact ⟨⟨z,hl⟩,hz,hj.le⟩
  have he : StrictLimitPoints {j : Iio i | j.val ∈ X} =
      {j : Iio i | j.val ∈ StrictLimitPoints X} := by
    ext j
    constructor
    · rintro ⟨⟨x,hx⟩,h⟩
      refine ⟨⟨x.val,hx⟩,fun t ht => ?_⟩
      obtain ⟨z,hz,hl,hu⟩ := h ⟨t,ht.trans j.property⟩ ht
      exact ⟨z.val,hz,hl,hu⟩
    rintro ⟨⟨x,hx⟩,h⟩
    refine ⟨⟨⟨x,hx.trans j.property⟩,hx⟩,fun t ht => ?_⟩
    obtain ⟨z,hz,hl,hu⟩ := h t.val ht
    exact ⟨⟨z,hu.trans j.property⟩,hz,hl,hu⟩
  exact he ▸ strictLimitPoints_isClub hi.ne' hco

end RawCutAccumulation

section StripeFullJump

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}
  {D : Set (Iio i)} {a d : ℕ} {S : Set (Point δ)}

/-- A fixed row escaping the first block must get beyond the
corresponding successor of its endpoint. We use the original
finite-row range, not a guessed local exact value. -/
theorem TracePlateau.step_of_escape (p : TracePlateau k μ G T d)
    (h : CutRowData k μ G C) (hU : CutLaw T j U)
    (hv : HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν))
    (hh : horizontalRow k 0 j < ν) :
    finStep (omegaStep (k j)) (n+1) ≤ ν := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ T) hU.strict_limit)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large j)
  by_contra! hn
  have htop : omegaStep (k j) < μ := by
    letI := Cardinal.noMaxOrder h.uncountable.le
    obtain ⟨l,hjl⟩ := exists_gt j
    obtain ⟨m,hm,hlm⟩ := stationary_isCofinal p.stationary l
    exact (omegaStep_le (h.strict (hjl.trans_le hlm)) (p.singular _ hm)).trans_lt (h.below m)
  have hr := p.rows n ν (hn.trans (finStep_lt htop h.singular _)) ⟨U,hU.ultra,
    fun he => (hU.ultra.small_iff_not_eventually _).mp he
      (U.eventually_mono hU.sites fun _ hu => hu.1),hv⟩
  obtain ⟨m,_,he⟩ := finite_level_of_row hs
    ((base_lt_horizontalRow k 0 j).trans hh) hn hr
  exact (finStep_lt_omegaStep (k j) (m+1)).not_ge
    (((Order.le_succ _).trans hh.le).trans_eq he)

/-- Every actual tail law on the stripe suffices, even when the
new station has countable cofinality. -/
theorem RawCutStripe.full_rows (p : RawCutStripe k G i X d)
    (h : CutRowData k μ G C) (q : TracePlateau k μ G T a)
    (f : FrozenTrace k G C i D) (hj : StripeStation C i D j)
    (hs : X ⊆ T) (hU : CutLaw X j U) :
    ∃ τ, FullRowsOn k U j (max d a) τ := by
  obtain ⟨τ,hτ,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun x => rowArray_regular h.aleph (x,0)) hU.ultra
  have hall (n : ℕ) (hn : max d a ≤ n) : ∃ ν ≤ τ,
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) ∧
        finStep (omegaStep (k j)) (n+1) ≤ ν := by
    obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
      (fun t => finStep_regular (h.aleph t) n) hU.ultra
    have hh := p.above h f hj (PeakReadings.point_size h.aleph h.size) hU.strict_limit
      (hU.stripe (v := fun _ => n+1) (fun _ _ => Or.inr
        (Nat.lt_succ_of_le ((le_max_left d a).trans hn)))) hv
    exact ⟨ν,q.pure_le_terminal h.aleph h.size h.system (hU.enlarge hs) ht
      ((le_max_right _ _).trans hn) hv,hv,q.step_of_escape h (hU.enlarge hs) hv hh⟩
  refine ⟨τ,ht,?_,hall⟩
  refine lt_of_le_of_ne ?_ (fun he =>
    (omegaStep_singular ((h.aleph j).trans (lt_omegaStep _).le)).not_isRegular (he.symm ▸ hτ))
  by_contra! hlt
  obtain ⟨n,hn⟩ := below_omegaStep hlt
  obtain ⟨ν,hv,_,hν⟩ := hall (max (max d a) n) (le_max_left _ _)
  exact hn.not_ge ((((finStep_strictMono _).monotone
    (Nat.succ_le_succ (le_max_right (max d a) n))).trans hν).trans hv)

end StripeFullJump

section CountableFullRows

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}
  {D : Set (Iio i)} {a d : ℕ} {S : Set (Point δ)}

/-- Uncountable source cuts descend to countable ones by intersecting
a frozen local club with the accumulation points of a cofinal stripe.
This does not intersect stationary sets, nor assume the stripe belongs
to the original law. -/
theorem TracePlateau.countable_full_rows (p : TracePlateau k μ G T d)
    (h : CutRowData k μ G C) (hc : IsClub C) (hd : δ.IsRegular)
    (hf : FiniteRowClub k μ) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hbad : ¬ OmegaOneClub k μ) :
    ∃ a ≥ d, PcfProject.Stationary {i | Order.cof (Iio i) = ℵ₀ ∧
      ∃ U, CutLaw T i U ∧ ∃ τ, FullRowsOn k U i a τ} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne h.uncountable.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr h.uncountable : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  obtain ⟨_,_,a,ha,hs⟩ := p.stationary_full_rows hf h.singular hd h.uncountable h.large
    h.below h.strict h.continuous he h.vertical h.system hbad
  let Y := {i | Order.cof (Iio i) = ℵ₀ ∧
    ∃ b ≥ d, ∃ U, CutLaw T i U ∧ ∃ τ, FullRowsOn k U i b τ}
  have hy : PcfProject.Stationary Y := by
    intro A hA
    have hAC := hA.inter hcf hc
    obtain ⟨i,⟨_,_,_,W,hW,_,τ,ht⟩,hi⟩ := hs _ (strictLimitPoints_isClub hcf hAC.isCofinal)
    rcases (aleph0_le_cof_initial hi).eq_or_lt with hl|hu
    · exact ⟨i,⟨hl.symm,a,ha,W,hW,τ,ht⟩,
        (strictLimitPoints_subset_of_dirSupClosed hAC.dirSupClosed hi).1⟩
    have hh : horizontalRow k 0 i < τ :=
      (finStep_lt_omegaStep (omegaStep (k i)) 1).trans ht.2.1
    obtain ⟨D,f⟩ := h.local_club hu
    obtain ⟨X,hX,_,m,w⟩ := h.raw_stripe (Y := Set.univ) hu hW ht.1 hh
      (W.eventually_of_forall (fun j => Set.mem_univ j))
    obtain ⟨j,hj,hD,hx,hE⟩ := countable_stations_reflect hu _
      (f.club.inter hu.ne' ((w.local_acc hu).inter hu.ne' (initial_club_at_accumulation hAC hi)))
    have hj' : StripeStation C i D j.val := Or.inr ⟨hE.2,j.property,hD⟩
    obtain ⟨Z,hZ⟩ := prefix_cut_exists (show j.val ∈ StrictLimitPoints X from hx)
    have hsub : X ⊆ T := hX.trans inter_subset_left
    exact ⟨j.val,⟨hj,max m d,le_max_right _ _,Z,hZ.enlarge hsub,
      w.full_rows h p f hj' hsub hZ⟩,hE.1⟩
  choose! g hg hw using fun i (hi : i ∈ Y) => hi.2
  obtain ⟨b,E,hE,hS,heq⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hy
  obtain ⟨i,hi,_⟩ := stationary_meets_club hS IsClub.univ
  refine ⟨b,(hg i (hE hi)).trans_eq (heq hi),stationary_mono ?_ hS⟩
  intro l hl
  exact ⟨(hE hl).1,(show g l = b from heq hl) ▸ hw l (hE hl)⟩

end CountableFullRows

end InfinitaryCombinatorics.PCF
