import InfinitaryCombinatorics.PCF.PpClubDichotomy

/-!
# Finding the exact initial cut of a spectrum member

For Sh:805, §2, we distinguish the global assertion about labels
below a singular cardinal from the assertion about the spectra of
initial segments. We locate the first cut where the *given*
possible cofinality occurs. The factors may repeat.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {τ μ : Cardinal.{u}}
  {S T : Set I}

theorem OnSupport.lower (h : OnSupport a S τ) (hr : ∀ i, (a i).IsRegular) :
    ∃ i ∈ S, a i ≤ τ := by
  obtain ⟨i,hi⟩ := ((possible_restrict_iff hr S).mpr h).lower (fun i => hr i.val)
  exact ⟨i.val,i.property,hi⟩

theorem OnSupport.split (h : OnSupport a S τ) (T : Set I) :
    OnSupport a (S ∩ T) τ ∨ OnSupport a (S \ T) τ := by
  classical
  obtain ⟨U,hu,hs,ht⟩ := h
  by_cases hx : U.Small (· ∈ (S ∩ T : Set I))
  · right
    exact ⟨U,hu,fun hy => hs (U.subset_small (U.union_small hx hy)
      fun i hi => if h : i ∈ T then Or.inl ⟨hi,h⟩ else Or.inr ⟨hi,h⟩),ht⟩
  exact Or.inl ⟨U,hu,hx,ht⟩

theorem OnSupport.point_or_erase (h : OnSupport a S τ) (hr : ∀ i, (a i).IsRegular)
    (i : I) : (i ∈ S ∧ a i = τ) ∨ OnSupport a (S \ {i}) τ := by
  rcases h.split {i} with hs | hs
  · have hx := (possible_restrict_iff hr _).mpr hs
    have hfin : (S ∩ {i}).Finite := (finite_singleton i).subset inter_subset_right
    letI := hfin.to_subtype
    obtain ⟨⟨j,hm,he⟩,ht⟩ :=
      (finite_possible_iff _ (fun j : ↥(S ∩ {i}) => hr j.val) _).mp hx
    change j = i at he
    subst j
    exact Or.inl ⟨hm,ht⟩
  exact Or.inr hs

theorem OnSupport.truncate (h : OnSupport a S τ) (hr : ∀ i, (a i).IsRegular) :
    OnSupport a (S ∩ {i | a i ≤ τ}) τ := by
  rcases h.split {i | a i ≤ τ} with hx | hx
  · exact hx
  obtain ⟨i,hi,hl⟩ := hx.lower hr
  exact (hi.2 hl).elim

variable [LinearOrder I] [WellFoundedLT I] {k : I → Cardinal.{u}}

/-- If no coordinate gives the answer, the first supporting cut
is a genuine accumulation index. No bound on its pseudopower and
no arithmetic hypothesis on μ is used. -/
theorem OnSupport.first_cut (h : OnSupport a S τ) (ht : τ < μ)
    (hr : ∀ i, (a i).IsRegular) (hm : ∀ i, k i ≤ a i)
    (hg : Monotone k) (hc : ContinuousBelow k) (he : ∀ ξ < μ, ∃ i, ξ < k i) :
    (∃ i ∈ S, a i = τ) ∨
      ∃ i ∈ StrictLimitPoints S, k i ≤ τ ∧ OnSupport a (S ∩ Iio i) τ ∧
        ∀ j < i, ¬ OnSupport a (S ∩ Iic j) τ := by
  let T := {i | OnSupport a (S ∩ Iic i) τ}
  have cut (j) (hj : τ < k j) : j ∈ T := by
    refine (h.truncate hr).mono fun i hi => ⟨hi.1,le_of_not_gt fun hij => ?_⟩
    exact hj.not_ge ((hg hij.le).trans ((hm i).trans hi.2))
  obtain ⟨s,hs⟩ := he _ ht
  obtain ⟨i,hi,hmin⟩ := wellFounded_lt.has_min T ⟨s,cut s hs⟩
  change OnSupport a (S ∩ Iic i) τ at hi
  rcases hi.point_or_erase hr i with hx | hx
  · exact Or.inl ⟨i,hx.1.1,hx.2⟩
  have hw : OnSupport a (S ∩ Iio i) τ :=
    hx.mono fun j hj => ⟨hj.1.1,lt_of_le_of_ne hj.1.2 hj.2⟩
  have hl : i ∈ StrictLimitPoints S := by
    obtain ⟨j,hj,_⟩ := hw.lower hr
    refine ⟨⟨j,hj.2⟩,fun z hz => ?_⟩
    by_contra! hno
    exact hmin z (hw.mono fun y hy =>
      ⟨hy.1,le_of_not_gt fun hzy => (hno y hy.1 hzy).not_gt hy.2⟩) hz
  refine Or.inr ⟨i,hl,le_of_not_gt fun hbad => ?_,hw,fun j hj hw' => hmin j hw' hj⟩
  have hi' := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ S) hl)
  obtain ⟨j,hj,hτ⟩ := hc _ hi' _ hbad
  exact hmin j (cut j hτ) hj

/-- Initial spectra determine global labels below μ. Only the
values at or above the cut require a test. -/
theorem OnSupport.in_range_of_cuts (h : OnSupport a S τ) (ht : τ < μ)
    (hr : ∀ i, (a i).IsRegular) (hm : ∀ i, k i ≤ a i)
    (hg : Monotone k) (hc : ContinuousBelow k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hs : ∀ i ∈ StrictLimitPoints S, ∀ ν, k i ≤ ν →
      OnSupport a (S ∩ Iio i) ν → ν = a i) :
    τ ∈ range a := by
  rcases h.first_cut ht hr hm hg hc he with ⟨i,_,hi⟩ | ⟨i,hi,hl,hh,_⟩
  · exact ⟨i,hi⟩
  exact ⟨i,(hs i hi τ hl hh).symm⟩

end InfinitaryCombinatorics.PCF
