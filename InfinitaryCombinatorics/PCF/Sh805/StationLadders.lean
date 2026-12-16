import InfinitaryCombinatorics.PCF.PrescribedPpCuts
import InfinitaryCombinatorics.PCF.Sh805.LocalRows

/-!
# Giving simultaneous tests a genuine ladder

The law obtained by thinning is a new law on the same points, not
an assertion that an arbitrarily chosen ladder is large.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v

section TerminalGap

variable {δ μ τ ν : Cardinal.{u}} {k a : Point δ → Cardinal.{u}}
  {i q : Point δ} {C X T Y : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ)}

theorem omegaStep_monotone : Monotone (omegaStep : Cardinal.{u} → Cardinal.{u}) := by
  intro α β h
  exact ciSup_le fun n => ((finStep_strictMono_base n).monotone h).trans
    (finStep_lt_omegaStep β n).le

end TerminalGap

section OmegaSquareCut

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)}

/-- Supremum of the finite iterates of the ω-successor block. -/
noncomputable def omegaSquareStep (χ : Cardinal.{u}) : Cardinal.{u} :=
  ⨆ n : ℕ, omegaStep^[n] χ

end OmegaSquareCut

section SquareBlocks

variable {δ μ τ ν θ χ ξ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C : Set (Point δ)} {U : Ideal (Point δ)}

theorem le_iterate_omegaStep (χ : Cardinal.{u}) (n : ℕ) :
    χ ≤ omegaStep^[n] χ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (lt_omegaStep _).le

theorem regular_below_square (ht : τ.IsRegular) (hω : ℵ₀ < τ)
    (hle : τ ≤ omegaSquareStep χ) : ∃ n : ℕ, τ ≤ omegaStep^[n] χ := by
  by_contra! hn
  let a (m : ULift.{u} ℕ) := omegaStep^[m.down] χ
  have hsup : (⨆ m, a m) < τ := iSup_lt_of_lt_cof_ord
    (by simpa only [mk_uLift,mk_nat,lift_aleph0,ht.cof_ord] using hω) (fun m => hn m.down)
  exact hle.not_gt (lt_of_le_of_lt (ciSup_le fun n =>
    le_ciSup (f := a) Cardinal.bddAbove_of_small (ULift.up n)) hsup)

end SquareBlocks

section StationRowLadder

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {J : Type v}

/-- All functions and laws remain on the original index domain. M can
include countably many separate requirements on the chosen ladder. -/
structure StationRowLadder (k : Point δ → Cardinal.{u}) (X : Set (Point δ)) (i : Point δ)
    (M : ℕ → Point δ → Prop) (v : ℕ → Point δ → ℕ)
    (e : ℕ → Point δ) (c : ℕ → Cardinal.{u}) : Prop where
  increasing : StrictMono e
  sites : ∀ m, e m ∈ X ∩ Iio i
  finalSeg : ∀ t < i, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => t < j
  tests : ∀ n, ((Ideal.finiteSet ℕ).pushforward e).Eventually (M n)
  actual : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l)
    ((Ideal.finiteSet ℕ).pushforward e)) (length (c n))
  stable : ∀ U : Ideal (Point δ), U.IsUltrafilterDual → ((Ideal.finiteSet ℕ).pushforward e).Le U →
    ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U) (length (c n))

theorem StationRowLadder.read (p : StationRowLadder k X i M v e c)
    (hv : ∀ l, v n l = m) :
    ∃ U : Ideal (Point δ), CutLaw X i U ∧
      HasTrueCofinality (frame (horizontalRow k m) U) (length (c n)) := by
  obtain ⟨U,hU,he⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper (I := ℕ) |>.pushforward e)
  have h : CutLaw X i U :=
    ⟨hU,he _ ((Ideal.finiteSet ℕ).eventually_of_forall p.sites),
      fun l hl => he _ (p.finalSeg _ hl)⟩
  have ha : (fun l => horizontalRow k (v n l) l) = horizontalRow k m := by
    funext l
    rw [hv]
  exact ⟨U,h,ha ▸ p.stable U hU he n⟩

end StationRowLadder

section PrescribedStation

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {J : Type v}

theorem CutLaw.prescribed_station (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) (hM : ∀ n, U.Eventually (M n))
    (v : ℕ → Point δ → ℕ) [Countable J] (W : J → Point δ → Prop)
    (hW : ∀ j, U.Eventually (W j)) :
    ∃ e c, StationRowLadder k X i M v e c ∧
      ∀ j, ((Ideal.finiteSet ℕ).pushforward e).Eventually (W j) := by
  obtain ⟨R,hR,he⟩ := Order.exists_cof_eq (Iio i)
  let _ : Countable R := (le_aleph0_iff_set_countable.mp (he.trans hi).le).to_subtype
  let P : R ⊕ ℕ ⊕ J → Point δ → Prop :=
    Sum.elim (fun t l => t.val.val < l) (Sum.elim M W)
  have hp : LawPositive (fun K => ∀ y, K.Eventually (P y)) (X ∩ Iio i) := by
    refine ⟨U,hU.ultra,?_,hU.sites⟩
    rintro (t|m|j)
    · exact hU.finalSeg _ t.val.property
    · exact hM m
    exact hW j
  have ht (K : Ideal (Point δ)) (hw : ∀ y, K.Eventually (P y)) (l : Point δ) (hl : l < i) :
      K.Eventually fun x => l < x := by
    obtain ⟨t,ht,hle⟩ := hR ⟨l,hl⟩
    exact K.eventually_mono (hw (.inl ⟨t,ht⟩)) fun _ hx => lt_of_le_of_lt
      (show l ≤ t.val from hle) hx
  have hn : ∀ K : Ideal (Point δ), K.IsUltrafilterDual → K.Eventually (· ∈ (X ∩ Iio i : Set (Point δ))) →
      (∀ y, K.Eventually (P y)) → ∀ l, K ≠ Ideal.excludePoint l := by
    rintro _ _ hs hw l rfl
    have hl := (Ideal.excludePoint_eventually_iff l _).mp hs
    exact (lt_irrefl l) ((Ideal.excludePoint_eventually_iff l _).mp (ht _ hw l hl.2))
  obtain ⟨e,c,hm,he',hw,hc,hs⟩ := simultaneous_frechet_minima
    (a := fun n l => horizontalRow k (v n l) l) hp hn
    (fun n l => rowArray_regular h.aleph (l,v n l))
    (fun n l => (h.size l).trans (base_lt_horizontalRow k (v n l) l))
  exact ⟨e,c,⟨hm,he',ht _ hw,fun n => hw (.inr (.inl n)),hc,hs⟩,
    fun j => hw (.inr (.inr j))⟩

end PrescribedStation

section StationReadingCap

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {J : Type v}

/-- Every selected coordinate is bounded above by its actual value on U;
the specified countable sets of strictly lower values are all avoided. -/
theorem CutLaw.station_cap (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀) (hM : ∀ n, U.Eventually (M n))
    (ht : ∀ n, HasTrueCofinality (frame (fun l => horizontalRow k (v n l) l) U)
      (length (β n))) {B : ℕ → Set Cardinal.{u}}
    (hc : ∀ n, (B n).Countable) (hl : ∀ n, ∀ ν ∈ B n, ν < β n) :
    ∃ e c, StationRowLadder k X i M v e c ∧ c ≤ β ∧ ∀ n, c n ∉ B n := by
  let r (n : ℕ) (l : Point δ) := (l,v n l)
  let _ : ∀ n, Countable (B n) := fun n => (hc n).to_subtype
  let W : ℕ ⊕ (Σ n, B n) → Point δ → Prop :=
    Sum.elim (fun n l => r n l ∈ G (β n)) (fun t l => r t.1 l ∉ G t.2.val)
  have hu (n : ℕ) := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (PeakReadings.point_size h.aleph h.size)
    hU.ultra.1 (r n)).mp (ht n)
  have hw : ∀ t, U.Eventually (W t) := by
    rintro (n|⟨n,ν,hν⟩)
    · exact (hu n).1
    exact (hu n).2 ν (hl n ν hν)
  obtain ⟨e,c,p,hp⟩ := hU.prescribed_station h hi hM v W hw
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hk : K.IsProper := Ideal.finiteSet_isProper.pushforward _
  have hv (n : ℕ) := (h.system.readout_iff (rowArray_regular h.aleph)
    (rowArray_progressive h.aleph h.size) (PeakReadings.point_size h.aleph h.size)
    hk (r n)).mp (p.actual n)
  refine ⟨e,c,p,fun n => le_of_not_gt fun hlt => ?_,fun n hn => ?_⟩
  · exact hk.not_eventually_of_forall_not (fun _ hh => hh.2 hh.1)
      (K.eventually_and (hp (.inl n)) ((hv n).2 (β n) hlt))
  exact hk.not_eventually_of_forall_not (fun _ hh => hh.2 hh.1)
    (K.eventually_and (hv n).1 (hp (.inr ⟨n,c n,hn⟩)))

end StationReadingCap

section SquareLabelCode

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

/-- No regular above the base and at most its ω² step is left out. -/
noncomputable def squareCode (L : Cardinal.{u}) (n : ℕ) : Cardinal.{u} :=
  finStep (omegaStep^[n.unpair.1] L) (n.unpair.2+1)

theorem squareCode_of_regular (h : ℵ₀ ≤ L) (hr : τ.IsRegular)
    (hl : L < τ) (hu : τ ≤ omegaSquareStep L) : ∃ n : ℕ, τ = squareCode L n := by
  obtain ⟨m,hm⟩ := regular_below_square hr (h.trans_lt hl) hu
  clear hu
  induction m with
  | zero => exact (hl.not_ge hm).elim
  | succ m ih =>
    rcases le_or_gt τ (omegaStep^[m] L) with hb|hb
    · exact ih hb
    rw [Function.iterate_succ_apply'] at hm
    have hlt := hm.lt_of_ne (fun he => (omegaStep_singular
      (h.trans (le_iterate_omegaStep L m))).2 (he ▸ hr).cof_ord)
    obtain ⟨n,hn⟩ := below_omegaStep hlt
    obtain ⟨r,he⟩ := mem_finStep_interval hb hn.le
    exact ⟨Nat.pair m r.val,by simpa only [squareCode,Nat.unpair_pair] using he⟩

end SquareLabelCode

section CutProductGap

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

theorem CutLaw.gap_of_above (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hg : Order.succ (k i) < τ) : ∀ j < i, omegaStep (k j) < k i := by
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ X) hU.strict_limit)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large i)
  intro j hj
  refine lt_of_le_of_ne (omegaStep_le (h.strict hj) hs) fun he => ?_
  let a := horizontalRow k 0
  have hr (x) : (a x).IsRegular := rowArray_regular h.aleph (x,0)
  have hconst : HasTrueCofinality (frame (fun _ => a j) U) (length (a j)) :=
    constant_tcf (hr j) ((h.size j).trans (base_lt_horizontalRow k 0 j)) hU.ultra.1
  have heq : U.Eventually fun t => a j = a t := by
    apply U.eventually_mono (U.eventually_and (hU.finalSeg _ hj) hU.sites)
    rintro t ⟨hjt,_,hti⟩
    exact congrArg Order.succ (le_antisymm (omegaStep_monotone (h.strict hjt).le)
      ((omegaStep_le (h.strict hti) hs).trans_eq he.symm))
  have hv := unique_tcf a
    (tcf_of_eventual_eq (fun _ => hr j) hr hU.ultra.1 (hr j) heq hconst) ht
  exact hg.ne ((congrArg Order.succ he.symm).trans hv)

/-- Terminal and variable positive heights are treated together. -/
theorem CutRowData.below_at_gap (h : CutRowData k μ G C) (hs : (k i).IsSingular)
    (hgap : ∀ j < i, omegaStep (k j) < k i) (hj : j < i) (n : ℕ) :
    horizontalRow k n j < k i := by
  cases n with
  | zero => exact hs.isSuccLimit.succ_lt (hgap _ hj)
  | succ n => exact finStep_lt (h.strict hj) hs _

end CutProductGap

section LadderOrdinaryValue

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

/-- The upper bound on the factors is needed only along the
ladder. Restrict to its range before applying the representation
theorem, without reindexing the entire ambient product. -/
theorem StationRowLadder.represented (p : StationRowLadder k X i M v e c)
    (h : CutRowData k μ G C) (hi : Order.cof (Iio i) = ℵ₀)
    (hgap : ∀ j < i, omegaStep (k j) < k i) (n : ℕ) :
    Represented (k i) (k i).ord.cof (c n) ∧ c n ≤ pseudopower (k i) := by
  let K := (Ideal.finiteSet ℕ).pushforward e
  have hk : K.IsProper := Ideal.finiteSet_isProper.pushforward _
  have he : K.Eventually (· ∈ range e) :=
    (Ideal.finiteSet ℕ).eventually_of_forall (fun m => mem_range_self m)
  obtain ⟨U,hU,hu⟩ := exists_ultrafilterDual_ideal_extending _ hk
  have hcut : CutLaw X i U := ⟨hU,hu _ ((Ideal.finiteSet ℕ).eventually_of_forall p.sites),
    fun t ht => hu _ (p.finalSeg _ ht)⟩
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ X) hcut.strict_limit)
  have hs := h.continuous.singular h.strict hl h.uncountable (h.large i)
  let a (j) := horizontalRow k (v n j) j
  have hr (j) : (a j).IsRegular := rowArray_regular h.aleph (j,v n j)
  obtain ⟨ν,hν,ht⟩ := ultra_tcf_indexed hr hU
  have hv : (c n).IsRegular := unique_tcf a ht (p.stable U hU hu n) ▸ hν
  obtain ⟨hb,hb'⟩ := restrict_tcf (S := range e) hr hk hv (p.actual n) he
  have hw : #(range e) ≤ (k i).ord.cof := by
    rw [h.continuous.cof_eq_at h.strict hl,hi]
    exact le_aleph0_iff_set_countable.mpr (countable_range e)
  have hbelow (j : range e) : a j.val < k i := by
    obtain ⟨_,m,rfl⟩ := j
    exact h.below_at_gap hs hgap (p.sites m).2 _
  have hrep : GammaRepresentable (k i) (Order.succ (k i).ord.cof) ℵ₀ (c n) := by
    refine GammaRepresentable.of_product hs (Order.succ_le_iff.mpr hs.cof_ord_lt)
      (Order.lt_succ_iff.mpr hw) (fun j : range e => hr j.val) hbelow
      hb (complete_aleph0 _) ?_ hv hb'
    intro ξ hξ
    obtain ⟨t,ht',hx⟩ := h.continuous i hl _ hξ
    change K.Small (fun l => ∃ j : range e, j.val = l ∧ ¬ ξ < a j.val)
    apply K.subset_small (p.finalSeg t ht')
    rintro _ ⟨j,rfl,hj⟩ hlt
    exact hj (hx.trans ((h.strict hlt).trans (base_lt_horizontalRow k _ _)))
  exact ⟨(gammaRepresentable_aleph0_iff hs hs.cof_ord_lt).mp hrep,
    hrep.le_pp.trans_eq (ppGammaStrict_cof hs)⟩

end LadderOrdinaryValue

end InfinitaryCombinatorics.PCF
