import InfinitaryCombinatorics.PCF.OmegaSuccessors
import InfinitaryCombinatorics.PCF.SpectrumSamples

/-!
# Tail labels when the pseudopower is below the second ω limit

A countable list of *possible* labels at the minimal width suffices:
it is immaterial whether the larger support has countable cofinality.
This specializes the compression argument of Shelah, Sh:E12, Note 6.12
for use at the cuts of Gitik–Schindler–Shelah, Sh:805, Theorem 2.7.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {κ ν : Cardinal.{u}} {I : Type u} {S : Set I} {a : I → Cardinal.{u}}

/-- An explicit list for the open interval from κ to κ^(+ω+ω).
Only regular labels are listed; the intermediate ω-limit is singular. -/
theorem regular_two_block_list (hk : ℵ₀ ≤ κ) {θ : Cardinal.{u}} (hθ : ℵ₀ ≤ θ) :
    ∃ l : Point θ → Cardinal.{u}, ∀ ν, κ < ν → ν.IsRegular →
      ν < omegaStep (omegaStep κ) → ν ∈ range l := by
  let L := ULift.{u} ℕ ⊕ ULift.{u} ℕ
  have hL : #L = ℵ₀ := by
    simp only [L,mk_sum,mk_uLift,mk_nat,lift_aleph0,lift_id,add_eq_self le_rfl]
  obtain ⟨e⟩ := (show Nonempty (L ↪ Point θ) from hL.trans_le (hθ.trans_eq
    (mk_ord_toType _).symm))
  let f : L → Cardinal.{u} :=
    Sum.elim (fun n => finStep κ (n.down+1)) (fun n => finStep (omegaStep κ) (n.down+1))
  refine ⟨f ∘ Function.invFun e, fun ν hν hr hb => ?_⟩
  have h : ∃ x, ν = f x := by
    rcases lt_trichotomy ν (omegaStep κ) with hlt | heq | hgt
    · obtain ⟨n,hn⟩ := below_omegaStep hlt
      obtain ⟨i,hi⟩ := mem_finStep_interval hν hn.le
      exact ⟨.inl ⟨i.val⟩,hi⟩
    · exact ((omegaStep_singular hk).not_isRegular (heq ▸ hr)).elim
    obtain ⟨n,hn⟩ := below_omegaStep hb
    obtain ⟨i,hi⟩ := mem_finStep_interval hgt hn.le
    exact ⟨.inr ⟨i.val⟩,hi⟩
  obtain ⟨x,rfl⟩ := h
  exact ⟨e x,congrArg f (Function.leftInverse_invFun e.injective x)⟩

/-- A true cofinality computed on any support of size less than κ
is bounded by ordinary pp(κ), provided that pp(κ) stays below the
second ω-limit. No completeness beyond finite unions is required. -/
theorem TailWitness.le_pp_of_two_blocks (h : TailWitness a S κ ℵ₀ ν)
    (hk : κ.IsSingular) (hr : ∀ i, (a i).IsRegular)
    (ha : ∀ i, a i < κ) (hS : #S < κ)
    (hw : pseudopower κ < omegaStep (omegaStep κ)) :
    ν ≤ pseudopower κ := by
  have hσ := (isRegular_cof (isSuccLimit_ord hk.aleph0_le)).aleph0_le
  obtain ⟨l,hl⟩ := regular_two_block_list hk.aleph0_le hσ
  have hw' := (h.representable hk hS hr ha le_rfl).mono (Order.succ_le_iff.mpr hS) le_rfl
  have hsmall := (gamma_iff_of_short_spectrum hk isRegular_aleph0 hσ le_rfl
    hk.cof_ord_lt hk.cof_ord_lt (l := l) (fun τ ht => hl τ ht.2.1 ht.2.2.1
      (ht.le_pp.trans_lt ((ppGammaStrict_cof hk).trans_lt hw)))).mp hw'
  exact hsmall.le_pp.trans_eq (ppGammaStrict_cof hk)

end InfinitaryCombinatorics.PCF
