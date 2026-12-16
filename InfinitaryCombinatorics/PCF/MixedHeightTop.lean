import InfinitaryCombinatorics.PCF.MixedHeightSpectrum

/-!
# Locate the possible escaped values without a top pseudopower hypothesis
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

theorem topHeight.nonprincipal {U : Ideal (ULift.{u} ℕ)} (h : U.IsUltrafilterDual)
    (hn : ∀ i, U ≠ Ideal.excludePoint i) (μ : Cardinal.{u}) :
    ∀ ξ < omegaStep μ, U.Eventually (fun i => ξ < topHeight μ i) := by
  intro ξ hξ
  obtain ⟨n,hl⟩ := below_omegaStep hξ
  let F : Finset (ULift.{u} ℕ) := (Finset.range n).image ULift.up
  refine U.eventually_mono (h.eventually_not_mem_finset_of_forall_ne_excludePoint hn F) ?_
  rintro ⟨r⟩ hr
  have hh : n ≤ r := le_of_not_gt fun h' => hr
    (Finset.mem_image.mpr ⟨r,Finset.mem_range.mpr h',rfl⟩)
  exact hl.trans_le ((finStep_strictMono μ).monotone (Nat.succ_le_succ hh))

theorem topHeight.classify (hm : ℵ₀ ≤ μ) {T : Set (ULift.{u} ℕ)}
    (h : OnSupport (topHeight μ) T τ) :
    (∃ r ∈ T, topHeight μ r = τ) ∨
      (omegaStep μ < τ ∧ τ ≤ pseudopower (omegaStep μ) ∧
        TailWitness (topHeight μ) T (omegaStep μ) ℵ₀ τ) := by
  obtain ⟨U,hU,hn,ht⟩ := h
  have hr (r : ULift.{u} ℕ) : (topHeight μ r).IsRegular := finStep_regular hm r.down
  by_cases hs : ∃ i, U = Ideal.excludePoint i
  · obtain ⟨i,rfl⟩ := hs
    exact Or.inl ⟨i,not_not.mp hn,unique_tcf _ (principal_tcf _ hr i) ht⟩
  have hs₀ : ∀ i, U ≠ Ideal.excludePoint i := fun i hi => hs ⟨i,hi⟩
  have hW : TailWitness (topHeight μ) T (omegaStep μ) ℵ₀ τ :=
    ⟨true_length_regular hr hU.1 ht,U,hU.1,complete_aleph0 U,
      (hU.small_or_compl_small _).resolve_left hn,topHeight.nonprincipal hU hs₀ μ,ht⟩
  have ht' := omegaStep_singular hm
  have hs' : #T ≤ (omegaStep μ).ord.cof := by
    refine (mk_set_le T).trans ?_
    simp only [mk_uLift,mk_nat,lift_aleph0]
    exact (isRegular_cof (isSuccLimit_ord ht'.aleph0_le)).aleph0_le
  have hh := hW.representable ht' ht'.cof_ord_lt hr
    (fun r => finStep_lt_omegaStep μ (r.down+1)) hs'
  exact Or.inr ⟨hh.2.1,hh.le_pp.trans_eq (ppGammaStrict_cof ht'),hW⟩

end InfinitaryCombinatorics.PCF
