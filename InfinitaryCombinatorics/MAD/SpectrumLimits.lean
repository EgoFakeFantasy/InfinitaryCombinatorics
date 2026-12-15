import InfinitaryCombinatorics.MAD.Spectrum
import InfinitaryCombinatorics.MAD.KatetovRestriction

/-!
# Singular limits and simultaneous local MAD spectra

The singular-limit argument is Hechler's necessary condition as
presented in Shelah–Spinas, *Mad Spectra*, §0, pp. 1–2. We also record
which local cardinalities the refining family actually realizes. Only the
ZFC restrictions on a spectrum are at issue, not the consistency direction.
-/

namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A : Set (Set ℕ)} {s : Set ℕ} {κ ν : Cardinal.{0}}

/-- The members having infinite trace stay distinct on the new carrier. -/
theorem traceFamily_card (ha : ADFamily A) (s : Set ℕ) :
    #(traceFamily A s) = #(traces A s) := by
  let f (a : Set ℕ) := (Subtype.val : s → ℕ) ⁻¹' a
  have he (a) : Subtype.val '' f a = s ∩ a := by
    rw [show f a = (Subtype.val : s → ℕ) ⁻¹' a from rfl,
      image_preimage_eq_inter_range,Subtype.range_val,inter_comm]
  have eq : traceFamily A s = f '' traces A s := by
    ext b
    constructor
    · rintro ⟨hi,a,hm,rfl⟩
      exact ⟨a,⟨hm,by rw [← he]; exact hi.image Subtype.val_injective.injOn⟩,rfl⟩
    · rintro ⟨a,⟨hm,hi⟩,rfl⟩
      exact ⟨Infinite.of_image Subtype.val (by rwa [he]),a,hm,rfl⟩
  rw [eq]
  apply mk_image_eq_of_injOn
  intro a h b k e
  have hab : s ∩ a = s ∩ b := by rw [← he,e,he]
  by_contra hn
  apply h.2
  refine (ha.2 _ h.1 _ k.1 hn).subset ?_
  intro n hn
  exact ⟨hn.2,(show n ∈ s ∩ b from hab ▸ hn).2⟩

/-- No row from a different part of the refinement contributes. -/
theorem refinement_traces (ha : ADFamily A) {P : Set ℕ → Set (Set ℕ)}
    (hp : ∀ a ∈ A, MaximalOn (P a) a) (hs : s ∈ A) :
    traces (refinement A P) s = P s := by
  ext a
  constructor
  · rintro ⟨hm,hi⟩
    obtain ⟨b,hb,h⟩ := mem_refinement.mp hm
    by_cases e : s = b
    · rwa [e]
    · exact (hi ((ha.2 _ hs _ hb e).subset
        (inter_subset_inter_right _ ((hp _ hb).2.1 _ h)))).elim
  · intro h
    exact ⟨mem_refinement.mpr ⟨s,hs,h⟩,
      ((hp _ hs).1.1 _ h).mono (fun _ hx => ⟨(hp _ hs).2.1 _ h hx,hx⟩)⟩

/-- All prescribed local values occur in the same MAD family on ω. Each
test set is positive and carries a genuine MAD family on the subtype. -/
theorem spectrum_local (ha : MAD A) (k : A → Cardinal.{0})
    (hk : ∀ a, k a ∈ madCardinals) :
    ∃ M, MAD M ∧ ∀ a : A, ¬ InIdeal M a.val ∧ MAD (traceFamily M a.val) ∧
      #(traceFamily M a.val) = k a := by
  classical
  choose B hb hc using fun a : A => spectrum_on (hk a) (ha.1.2.1 _ a.property)
  let P : Set ℕ → Set (Set ℕ) := Function.extend (Subtype.val : A → Set ℕ) B (fun _ => ∅)
  have eq (a : A) : P a.val = B a := Subtype.val_injective.extend_apply _ _ _
  have hp (a) (h : a ∈ A) : MaximalOn (P a) a := by
    rw [eq ⟨a,h⟩]
    exact hb _
  have hm := refinement_mad ha hp
  refine ⟨_,hm,fun a => ?_⟩
  have size : #(traces (refinement A P) a.val) = k a := by
    rw [refinement_traces ha.1.2 hp a.property,eq,hc]
  have pos : ¬ InIdeal (refinement A P) a.val := by
    intro h
    have le := (spectrum_bounds (hk a)).1.trans_eq size.symm
    exact (aleph0_lt_boundingNumber.trans_le (boundingNumber_le_almostDisjointnessNumber.trans
      le)).not_ge (mk_le_aleph0_iff.mpr (ideal_traces_finite hm.1.2 h).countable.to_subtype)
  exact ⟨pos,traceFamily_mad hm pos,(traceFamily_card hm.1.2 _).trans size⟩

/-- The index set need not itself have a size in the spectrum. -/
theorem spectrum_sup_indexed {ι : Type} [Nonempty ι] (k : ι → Cardinal.{0})
    (hk : ∀ i, k i ∈ madCardinals) (hn : ν ∈ madCardinals)
    (hi : #ι ≤ ν) (hle : ν ≤ ⨆ i, k i) :
    (⨆ i, k i) ∈ madCardinals := by
  obtain ⟨M,hm,rfl⟩ := hn
  obtain ⟨e⟩ := hi
  let q : M → ι := Function.invFun e
  have hq : Function.Surjective q := Function.invFun_surjective e.injective
  have h := spectrum_refine hm (k ∘ q) (fun i => hk _)
  have eq : (⨆ i, (k ∘ q) i) = ⨆ i, k i := by
    change sSup (range (k ∘ q)) = sSup (range k)
    rw [range_comp,hq.range_eq,image_univ]
  rwa [eq,max_eq_right hle] at h

/-- Closure under *all* singular limits, including uncountable cofinality. -/
theorem spectrum_singular (hk : κ.IsSingular)
    (hl : ∀ μ < κ, ∃ ν ∈ madCardinals, μ < ν ∧ ν < κ) :
    κ ∈ madCardinals := by
  obtain ⟨S,hs,he⟩ := Order.exists_cof_eq κ.ord.ToType
  have hc : #S = κ.ord.cof := he.trans (Ordinal.cof_toType _)
  let o (i : S) := (Ordinal.ToType.mk.symm i.val).val
  choose k hm hlt hle using fun i : S => hl (o i).card
    (lt_ord.mp (Ordinal.ToType.mk.symm i.val).property)
  have hx (μ : Cardinal.{0}) (hμ : μ < κ) : ∃ i, μ < k i := by
    let x : κ.ord.ToType := Ordinal.ToType.mk ⟨μ.ord,ord_lt_ord.mpr hμ⟩
    obtain ⟨y,hy,hxy⟩ := hs x
    have ho : μ.ord ≤ o ⟨y,hy⟩ := by
      have h := Ordinal.ToType.mk.symm.monotone hxy
      simpa only [x,OrderIso.symm_apply_apply] using! h
    exact ⟨⟨y,hy⟩,(ord_le.mp ho).trans_lt (hlt _)⟩
  obtain ⟨ν,hn,hi,hν⟩ := hl _ hk.cof_ord_lt
  obtain ⟨i,_⟩ := hx _ hν
  letI : Nonempty S := ⟨i⟩
  have ub : BddAbove (range k) := ⟨κ,by rintro _ ⟨j,rfl⟩; exact (hle j).le⟩
  have eq : (⨆ j, k j) = κ := by
    refine le_antisymm (ciSup_le' (fun j => (hle j).le)) ?_
    by_contra! h
    obtain ⟨j,hj⟩ := hx _ h
    exact hj.not_ge (le_ciSup ub j)
  exact eq ▸ spectrum_sup_indexed k hm hn (hc.trans_le hi.le) (hν.le.trans_eq eq.symm)

/-- The usual sSup formulation of Hechler's singular-limit condition. -/
theorem spectrum_singular_limit (hk : κ.IsSingular)
    (hl : sSup (madCardinals ∩ Iio κ) = κ) : κ ∈ madCardinals := by
  apply spectrum_singular hk
  intro μ hμ
  have h : μ < sSup (madCardinals ∩ Iio κ) := hμ.trans_eq hl.symm
  obtain ⟨ν,hν,hle⟩ := exists_lt_of_lt_csSup' h
  exact ⟨ν,hν.1,hle,hν.2⟩

end InfinitaryCombinatorics.MADTheory
