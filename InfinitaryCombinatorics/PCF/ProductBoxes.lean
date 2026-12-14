import InfinitaryCombinatorics.PCF.DisagreementCut
import InfinitaryCombinatorics.PCF.RevisedPower
import InfinitaryCombinatorics.PCF.BlockCalculus

/-!
# Covering a large separated product by positive boxes

Abraham–Magidor, Cardinal Arithmetic, Theorem 8.14 and Claims 8.15–18.
The bounds refer to covering by fewer than σ blocks, not ≤ σ blocks.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {J : Ideal I} {σ θ : Cardinal.{u}}

/-- Separated rows of the target size and no larger separated family
suffice. The parameter σ bounds the number of blocks at each factor;
one uses regularity only after fixing the subset to be covered. -/
theorem product_boxes {A : I → Type u} (hj : J.IsProper)
    (hs : σ.IsRegular) (hi : #I < σ) (ht : σ ≤ θ)
    (hpow : ∀ r < σ, r ^ #I < σ)
    (hl : θ < #X) (he : disagreementNumber J A = #X)
    (hc : ∀ i, CoverBound (A i) θ θ σ #(A i)) :
    CoverBound X (θ ^ #I) θ σ #X := by
  have hp : 2 ^ #I < σ := hpow 2 (lt_of_lt_of_le (by simp) hs.aleph0_le)
  have hm := (hp.trans_le ht).trans hl
  obtain ⟨a,g,hg⟩ := coordinate_segments A
  have he' := (disagreementNumber_congr hj hg).trans he
  obtain ⟨F,hF,hsep,_⟩ := separated_realization hj (hm.trans_eq he'.symm)
  let e := (Cardinal.eq.mp (hF.trans he').symm).some
  obtain ⟨x⟩ := mk_ne_zero_iff.mp (zero_le.trans_lt hm).ne'
  have hn (i) : (Iio (g i)).Nonempty := ⟨_,((e x).val i).property⟩
  have sparse : Sparse J g #X := by
    rintro ⟨d,hd⟩
    exact (Order.lt_succ #X).not_ge ((mk_ord_toType _).symm.trans_le
      ((hd.le_number hj hn).trans_eq he'))
  refine box_cover_of_budget (ρ := σ) ((hs.aleph0_le.trans ht).trans hl.le) hm.le
    (hs.aleph0_le.trans ht) (aleph0_pos.trans_le hs.aleph0_le) hs.aleph0_le hp ?_
    sparse (hsep.diverse_segments (e := e.toEmbedding)) univ
    (J.eventually_of_forall fun i => mem_univ i)
    (fun i _ => ⟨σ,le_rfl,((hc i).pullback (hg i).le).enlarge (hg i).ge⟩)
  intro t ht'
  have hsup := iSup_lt_of_lt_cof_ord (hi.trans_eq hs.cof_ord.symm) ht'
  exact ⟨⨆ i, t i,fun i => le_ciSup (f := t) Cardinal.bddAbove_of_small i,
    hpow _ (add_one_lt_of_lt hs.aleph0_le hsup)⟩

/-- Theorem 8.14. No completeness of the ideal, regularity of the
factors, or strong limit is required. -/
theorem covSize_of_disagreement {A : I → Type u} (hj : J.IsProper)
    (hs : σ.IsRegular) (hi : #I < σ) (ht : σ ≤ θ)
    (hpow : ∀ r < σ, r ^ #I < σ) (hθ : θ ^ #I = θ)
    (hl : θ < #X) (he : disagreementNumber J A = #X)
    (hc : ∀ i, CoverBound (A i) θ θ σ #(A i)) :
    covSize X θ θ σ = #X := by
  have H := product_boxes hj hs hi ht hpow hl he hc
  rw [hθ] at H
  have h := covSize_spec (X := X) (κ := θ) le_rfl (one_lt_aleph0.trans_le hs.aleph0_le)
  exact le_antisymm (h.2 H) (CoverBound.base h.1 (hs.aleph0_le.trans ht)
    hl (one_lt_aleph0.le.trans (hs.aleph0_le.trans ht)))

/-- When 2^θ is affordable the cover refines to exact unions. -/
theorem exact_of_disagreement {A : I → Type u} (hj : J.IsProper)
    (hs : σ.IsRegular) (hi : #I < σ) (ht : σ ≤ θ)
    (hpow : ∀ r < σ, r ^ #I < σ) (hθ : θ ^ #I = θ)
    (hl : 2 ^ θ ≤ #X) (he : disagreementNumber J A = #X)
    (hc : ∀ i, CoverBound (A i) θ θ σ #(A i)) :
    ExactBound X θ σ #X := by
  have hx := (cantor θ).trans_le hl
  have H := product_boxes hj hs hi ht hpow hx he hc
  rw [hθ] at H
  exact H.trim_of_power ((hs.aleph0_le.trans ht).trans hx.le) hl

end InfinitaryCombinatorics.PCF
