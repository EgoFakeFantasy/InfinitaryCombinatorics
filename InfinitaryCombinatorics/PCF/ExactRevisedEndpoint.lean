import InfinitaryCombinatorics.PCF.SingularProductBoxes

/-!
# Two-parameter exact revised powers

Abraham–Magidor, Cardinal Arithmetic, Definition 8.2 and Theorem 8.20.
Keep the number of pieces separate from the size of the subsets.
Exact unions give a different invariant from covering at the endpoint.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set
universe u
variable {X : Type u} {L θ σ M κ ρ : Cardinal.{u}}

/-- The least size of a basis of ≤ θ sets on L giving *exact*
unions of < σ members. The argument order follows L^[σ,θ]. -/
noncomputable def exactRevisedPower (L σ θ : Cardinal.{u}) : Cardinal.{u} :=
  sInf {M | ExactBound (Point L) θ σ M}

theorem exactRevisedPower_spec (hs : 1 < σ) :
    IsLeast {M | ExactBound (Point L) θ σ M} (exactRevisedPower L σ θ) := by
  let P := {C : Set (Point L) | #C ≤ θ}
  have h : ExactBound (Point L) θ σ #P := by
    refine ⟨P,le_rfl,fun C h => h,fun S hS => ⟨{S},singleton_subset_iff.mpr hS,
      by simpa using hs,by simp⟩⟩
  obtain ⟨M,hM,hmin⟩ := Cardinal.lt_wf.has_min {M | ExactBound (Point L) θ σ M} ⟨_,h⟩
  have he : IsLeast {M | ExactBound (Point L) θ σ M} M :=
    ⟨hM,fun _ h => le_of_not_gt (hmin _ h)⟩
  exact (show exactRevisedPower L σ θ = M from he.csInf_eq).symm ▸ he

/-- Every singleton must itself be a member of an exact basis. -/
theorem ExactBound.base (h : ExactBound X θ σ M) (ht : 1 ≤ θ) : #X ≤ M := by
  obtain ⟨P,hP,_,hc⟩ := h
  have single (x : X) : {x} ∈ P := by
    obtain ⟨F,hF,_,he⟩ := hc {x} (by simpa using ht)
    obtain ⟨D,hD,hx⟩ := mem_sUnion.mp (he.symm ▸ (mem_singleton x) : x ∈ ⋃₀ F)
    have hd : D = {x} := Subset.antisymm
      ((subset_sUnion_of_mem hD).trans he.le) (singleton_subset_iff.mpr hx)
    exact hd ▸ hF hD
  exact (mk_le_of_injective (f := fun x => (⟨{x},single x⟩ : P))
    (fun _ _ h => singleton_injective (congrArg Subtype.val h))).trans hP

/-- Increasing the number of allowed pieces does not change the basis. -/
theorem ExactBound.relax (h : ExactBound X θ σ M) (hs : σ ≤ ρ) :
    ExactBound X θ ρ M := by
  obtain ⟨P,hP,hb,hc⟩ := h
  refine ⟨P,hP,hb,fun S hS => ?_⟩
  obtain ⟨F,hF,hf,he⟩ := hc S hS
  exact ⟨F,hF,hf.trans_le hs,he⟩

theorem exactRevisedPower_le_iff (hs : 1 < σ) :
    exactRevisedPower L σ θ ≤ M ↔ ExactBound (Point L) θ σ M := by
  have h := exactRevisedPower_spec (L := L) (θ := θ) hs
  refine ⟨fun hM => ?_,fun he => h.2 he⟩
  obtain ⟨P,hP,hb,hc⟩ := h.1
  exact ⟨P,hP.trans hM,hb,hc⟩

/-- At singular strong limits the exact size is the covering number
with the ambient cardinal restored. This also includes θ = L. -/
theorem exactRevisedPower_low_cof (ht : θ.IsStrongLimit) (hs : σ.IsRegular)
    (hc : θ.ord.cof < σ) (hl : θ ≤ L) :
    exactRevisedPower L σ θ = max L (covSize (Point L) θ θ σ) := by
  have h1 := one_lt_aleph0.trans_le hs.aleph0_le
  have h := covSize_spec (X := Point L) (κ := θ) le_rfl h1
  have he : ExactBound (Point L) θ σ (exactRevisedPower L σ θ) :=
    (exactRevisedPower_spec h1).1
  apply le_antisymm
  · exact (exactRevisedPower_le_iff h1).mpr
      ((CoverBound.enlarge h.1 (le_max_right _ _)).exact_below ht hs hc
        (hl.trans (le_max_left _ _)) le_rfl)
  exact max_le ((mk_ord_toType _).symm.trans_le
    (he.base (one_lt_aleph0.le.trans ht.aleph0_le))) (h.2 he.cover)

/-- The singular endpoint differs from the ordinary covering parameter:
there the one block consisting of the whole space suffices. -/
theorem exactRevisedPower_self (ht : θ.IsStrongLimit) (hs : σ.IsRegular)
    (hc : θ.ord.cof < σ) :
    covSize (Point θ) θ θ σ = 1 ∧ exactRevisedPower θ σ θ = θ := by
  have h1 := one_lt_aleph0.trans_le hs.aleph0_le
  have h := covSize_spec (X := Point θ) (κ := θ) le_rfl h1
  have e : covSize (Point θ) θ θ σ = 1 := by
    apply le_antisymm
    · exact h.2 ⟨{Set.univ},by simp,fun C _ => (mk_set_le C).trans_eq (mk_ord_toType _),
        fun _ _ => ⟨{Set.univ},Subset.rfl,by simpa using h1,by simp⟩⟩
    obtain ⟨P,hP,_,hcov⟩ := h.1
    obtain ⟨F,hF,_,hU⟩ := hcov Set.univ (mk_univ.trans_le (mk_ord_toType _).le)
    obtain ⟨x⟩ := mk_ne_zero_iff.mp ((aleph0_pos.trans_le ht.aleph0_le).trans_eq
      (mk_ord_toType _).symm).ne'
    obtain ⟨C,hC,_⟩ := mem_sUnion.mp (hU (mem_univ x))
    exact (Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr ⟨⟨C,hF hC⟩⟩)).trans hP
  exact ⟨e,by rw [exactRevisedPower_low_cof ht hs hc le_rfl,e,
    max_eq_left (one_lt_aleph0.le.trans ht.aleph0_le)]⟩

/-- Where the power set of one block is affordable the two notions
agree. In particular, taking σ = θ gives the earlier revisedPower. -/
theorem exactRevisedPower_of_power (ht : ℵ₀ ≤ θ) (hs : 1 < σ) (hp : 2 ^ θ ≤ L) :
    exactRevisedPower L σ θ = covSize (Point L) θ θ σ := by
  have h := covSize_spec (X := Point L) (κ := θ) le_rfl hs
  have he : ExactBound (Point L) θ σ (exactRevisedPower L σ θ) :=
    (exactRevisedPower_spec hs).1
  have hl := (cantor θ).trans_le hp
  have hL := (mk_ord_toType L).symm.trans_le (CoverBound.base h.1 ht
    (hl.trans_eq (mk_ord_toType _).symm) (one_lt_aleph0.le.trans ht))
  refine le_antisymm ((exactRevisedPower_le_iff hs).mpr ?_) (h.2 he.cover)
  obtain ⟨P,hP,hb,hcov⟩ := h.1
  exact exactBound_of_power ((ht.trans hl.le).trans hL) hP
    (fun C hC => (power_le_power_left (by simp) (hb C hC)).trans (hp.trans hL)) hcov

/-- Pass from the open interval of uniform covers to a basis for
all targets up to and including the singular endpoint. -/
theorem UniformCovers.singular_endpoint (h : UniformCovers θ X)
    (ht : θ.IsStrongLimit) (hs : θ.IsSingular) (hl : θ ≤ #X) :
    ∃ σ < θ, σ.IsRegular ∧ θ.ord.cof < σ ∧ ExactBound X θ σ #X := by
  obtain ⟨δ,hd,hu,hcov⟩ := h
  let σ := Order.succ (max δ θ.ord.cof)
  have hσ : σ < θ := ht.isSuccLimit.succ_lt (max_lt hd hs.cof_ord_lt)
  have hr : σ.IsRegular := isRegular_succ (hu.le.trans (le_max_left _ _))
  have hc : θ.ord.cof < σ := (le_max_right _ _).trans_lt (Order.lt_succ _)
  have hd' : δ ≤ σ := (le_max_left _ _).trans (Order.le_succ _)
  have small (ρ) (hρ : ρ < θ) : CoverBound X θ ρ σ #X := by
    have hm := max_lt hd hρ
    obtain ⟨P,hP,hb,hc⟩ := hcov _ (le_max_left _ _) hm
    refine ⟨P,hP,fun C hC => (hb C hC).trans hm.le,fun S hS => ?_⟩
    obtain ⟨F,hF,hf,he⟩ := hc S (hS.trans (le_max_right _ _))
    exact ⟨F,hF,hf.trans_le hd',he⟩
  have H := strictCoverBound_of_smaller (ht.aleph0_le.trans hl) hl small
  exact ⟨σ,hσ,hr,hc,((H.shrink_limit ht.aleph0_le hr hc hl).include_limit
    ht.aleph0_le hr hc).to_exact ht hl⟩

/-- Abraham–Magidor 8.20. The same regular threshold works for
every larger piece budget and all nonzero target sizes up to θ. -/
theorem revised_gch_endpoint (ht : θ.IsStrongLimit) (hs : θ.IsSingular) (hl : θ ≤ L) :
    ∃ σ < θ, σ.IsRegular ∧ θ.ord.cof < σ ∧
      ∀ ρ, σ ≤ ρ → ∀ κ, 1 ≤ κ → κ ≤ θ → exactRevisedPower L ρ κ = L := by
  have hu := (isRegular_cof (isSuccLimit_ord ht.aleph0_le)).aleph0_le.trans_lt hs.cof_ord_lt
  have hL : #(Point L) = L := mk_ord_toType _
  have hx := hl.trans_eq hL.symm
  obtain ⟨σ,hσ,hr,hc,he⟩ := (uniform_covers ht hu (Point L)).singular_endpoint ht hs hx
  refine ⟨σ,hσ,hr,hc,fun ρ hρ κ h1 hk => ?_⟩
  have hp := (one_lt_aleph0.trans_le hr.aleph0_le).trans_le hρ
  have h := exactRevisedPower_spec (L := L) (θ := κ) hp
  have H := (he.cover.exact_below ht hr hc hx hk).relax hρ
  exact le_antisymm ((h.2 H).trans_eq hL)
    (hL.symm.trans_le (ExactBound.base h.1 h1))

end InfinitaryCombinatorics.PCF
