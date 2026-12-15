import InfinitaryCombinatorics.PCF.SigmaComplete

/-! Small-support cofinal families for complete ideals. Compare
Eisworth, Covering numbers and pcf theory, Lemma 3.1. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ θ σ : Cardinal.{u}}

/-- The bounded part of the universal families suffices. -/
theorem bounded_universal (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hμ : ℵ₀ ≤ μ) :
    ∃ D : Set (Section a), #D ≤ μ ∧ ∀ (U : Ideal I), U.IsUltrafilterDual →
      ∀ ν ≤ μ, HasTrueCofinality (frame a U) (length ν) →
      (frame a U).IsCofinalFamily (fun d : D => d.val) := by
  classical
  let X := Option (Point μ)
  let k : X → Cardinal.{u}
    | none => μ
    | some x => (Ordinal.ToType.mk.symm x).val.card
  have hk (θ) (h : θ ≤ μ) : θ ∈ range k := by
    rcases h.eq_or_lt with rfl | hlt
    · exact ⟨none,rfl⟩
    · exact ⟨some (Ordinal.ToType.mk ⟨θ.ord,ord_lt_ord.mpr hlt⟩),
        by simp only [k,OrderIso.symm_apply_apply,card_ord]⟩
  let z : Section a := fun i => Ordinal.ToType.mk ⟨0, (hr i).ord_pos⟩
  have hm (x) : k x ≤ μ := by
    cases x with
    | none => exact le_rfl
    | some y => exact (lt_ord.mp (Ordinal.ToType.mk.symm y).property).le
  have step (x : X) : ∃ d : Point μ → Section a, ∀ U : Ideal I, U.IsUltrafilterDual →
      HasTrueCofinality (frame a U) (length (k x)) → (frame a U).IsCofinalFamily d := by
    by_cases h : Possible a (k x)
    · obtain ⟨f,hf,_⟩ := universal_sequence hr hp h
      have he : #(Point (k x)) ≤ #(Point μ) :=
        (mk_ord_toType _).trans_le ((hm x).trans_eq (mk_ord_toType _).symm)
      obtain ⟨e⟩ := (show Nonempty (Point (k x) ↪ Point μ) from he)
      refine ⟨Function.extend e f (fun _ => z),fun U hu ht g => ?_⟩
      obtain ⟨α,hα⟩ := hf U hu ht g
      exact ⟨e α,by simpa only [e.injective.extend_apply] using hα⟩
    · refine ⟨fun _ => z,fun U hu ht => ?_⟩
      obtain ⟨ν,hν,h'⟩ := ultra_tcf_indexed hr hu
      exact (h ⟨(unique_tcf a h' ht) ▸ hν,U,hu,ht⟩).elim
  choose d hd using step
  let K := X × Point μ
  let f (p : K) := d p.1 p.2
  have size : #K = μ := by
    simp only [K,X,mk_prod,lift_id,mk_option,Point,mk_ord_toType,add_one_eq hμ,mul_eq_self hμ]
  refine ⟨range f,mk_range_le.trans_eq size,fun U hu ν hν ht g => ?_⟩
  obtain ⟨x,rfl⟩ := hk ν hν
  obtain ⟨t,h⟩ := hd x U hu ht g
  exact ⟨⟨_,mem_range_self (f := f) (x,t)⟩,h⟩

def GammaCofinal (a : I → Cardinal.{u}) (θ σ : Cardinal.{u}) (D : Set (Section a)) :=
  ∀ (g : Section a) (S : Set I), #S ≤ θ →
    ∃ F : Set D, #F < σ ∧ ∀ i ∈ S, ∃ d ∈ F, g i ≤ d.val i

/-- Failure on a small support produces a large true cofinality on a
positive subset, for a σ-complete ideal concentrating there. -/
theorem gamma_alternative (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : σ.IsRegular) (hμ : ℵ₀ ≤ μ) (θ : Cardinal.{u}) :
    (∃ D : Set (Section a), #D ≤ μ ∧ GammaCofinal a θ σ D) ∨
    ∃ (J : Ideal I) (S : Set I) (ν : Cardinal.{u}), J.IsProper ∧
      SetIdeal.CompleteBelow J σ ∧ #S ≤ θ ∧ J.Eventually (· ∈ S) ∧ μ < ν ∧ ν.IsRegular ∧
      Nonempty (PointwiseStrictScale (frame a J) (length ν)) := by
  classical
  obtain ⟨D,hD,hco⟩ := bounded_universal hr hp hμ
  by_cases h : GammaCofinal a θ σ D
  · exact Or.inl ⟨D,hD,h⟩
  unfold GammaCofinal at h
  push Not at h
  obtain ⟨g,S,hS,hbad⟩ := h
  let p (d : D) (i : I) := g i ≤ d.val i
  let K := coveredIdeal hs p
  have hn : ¬ K.Small (· ∈ S) := by
    rintro ⟨F,hF,h⟩
    obtain ⟨i,hi,hx⟩ := hbad F hF
    obtain ⟨d,hd,hle⟩ := h i hi
    exact (hx d hd).not_ge hle
  obtain ⟨T,ν,ht,hpos,hν,_,⟨s⟩⟩ := local_pcf hr hp hn
  have hj := (K.localize_isProper_iff (· ∈ T)).mpr hpos
  refine Or.inr ⟨_,S,ν,hj,complete_localize (covered_complete hs p) T,hS,
    K.subset_small K.empty_small (fun _ h => h.1 (ht h.2)),?_,hν,⟨s⟩⟩
  by_contra! hle
  obtain ⟨U,hu,hl⟩ := exists_ultrafilterDual_ideal_extending _ hj
  have hU := tcf_of_scale a hν ((s.withLargerIdeal U hl).toScale hu.isProper)
  obtain ⟨d,hd⟩ := hco U hu ν hle hU g
  exact hu.not_small_and_compl_small (p d)
    ⟨hl _ (K.le_localize (· ∈ T) _ (covered_single hs p d)),hd⟩

end InfinitaryCombinatorics.PCF
