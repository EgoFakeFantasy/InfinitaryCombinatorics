import InfinitaryCombinatorics.PCF.Universal

/-! The pointwise cofinality of a progressive product.
Adapted from PCFAlephOmega4/PcfProject/PcfPointwiseCover.lean (Apache-2.0).
Index one universal family per possible cofinality, then take finite
pointwise maxima using the original ultrafilter compactness theorem. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {a : I → Cardinal.{u}} {μ : Cardinal.{u}}

theorem Possible.le_pointwise (h : Possible a μ) : μ ≤ Order.cof (Section a) := by
  obtain ⟨_,U,_,ht⟩ := h
  obtain ⟨S,hs,he⟩ := Order.exists_cof_eq (Section a)
  refine (mk_length_level μ).symm.trans_le (le_trans ?_ he.le)
  apply ht.cardinal_le_of_cofinalFamily (fun x : S => x.val)
  intro g
  obtain ⟨x,hx,h⟩ := hs g
  exact ⟨⟨x,hx⟩,U.eventually_of_forall h⟩

theorem pointwise_cof (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hμ : Possible a μ) (hm : ∀ θ, Possible a θ → θ ≤ μ) :
    Order.cof (Section a) = μ := by
  classical
  let X := Option (Point μ)
  let k : X → Cardinal.{u}
    | none => μ
    | some x => (Ordinal.ToType.mk.symm x).val.card
  have hk (θ) (h : Possible a θ) : θ ∈ range k := by
    rcases (hm θ h).eq_or_lt with rfl | hlt
    · exact ⟨none,rfl⟩
    · exact ⟨some (Ordinal.ToType.mk ⟨θ.ord,ord_lt_ord.mpr hlt⟩),
        by simp only [k,OrderIso.symm_apply_apply,card_ord]⟩
  let z : Section a := fun i => Ordinal.ToType.mk ⟨0, (hr i).ord_pos⟩
  have step (x : X) : ∃ d : Point μ → Section a, ∀ U : Ideal I, U.IsUltrafilterDual →
      HasTrueCofinality (frame a U) (length (k x)) → (frame a U).IsCofinalFamily d := by
    by_cases h : Possible a (k x)
    · obtain ⟨f,hf,_⟩ := universal_sequence hr hp h
      have he : #(Point (k x)) ≤ #(Point μ) :=
        (mk_ord_toType _).trans_le ((hm _ h).trans_eq (mk_ord_toType _).symm)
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
  let J := Ideal.emptyOnly I
  have hc (U : Ideal I) (hu : U.IsUltrafilterDual) : (frame a U).IsCofinalFamily f := by
    obtain ⟨ν,hν,ht⟩ := ultra_tcf_indexed hr hu
    obtain ⟨x,rfl⟩ := hk ν ⟨hν,U,hu,ht⟩
    intro g
    obtain ⟨t,h⟩ := hd x U hu ht g
    exact ⟨(x,t),h⟩
  let F (s : Finset K) : Section a := fun i =>
    if h : s.Nonempty then s.sup' h (fun p => f p i) else z i
  have co : IsCofinal (range F) := by
    intro g
    obtain ⟨s,hs⟩ := (frame a J).exists_finset_pointwise_cover_of_forall_ultrafilterDual_isCofinalFamily
      f hc g
    refine ⟨F s,mem_range_self s,fun i => ?_⟩
    obtain ⟨p,hp',hle⟩ := hs i
    have hn : s.Nonempty := ⟨p,hp'⟩
    simp only [F,dif_pos hn]
    exact (show g i ≤ f p i from hle).trans (Finset.le_sup' (fun p => f p i) hp')
  have size : #K = μ := by
    simp only [K,X,mk_prod,lift_id,mk_option,Point,mk_ord_toType,add_one_eq hμ.1.aleph0_le,
      mul_eq_self hμ.1.aleph0_le]
  haveI : Infinite K := aleph0_le_mk_iff.mp (hμ.1.aleph0_le.trans_eq size.symm)
  exact le_antisymm ((Order.cof_le co).trans (mk_range_le.trans_eq
    ((mk_finset_of_infinite K).trans size))) hμ.le_pointwise

theorem pointwise_maximum [Nonempty I] (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    Possible a (Order.cof (Section a)) ∧
      HasTrueCofinality (frame a (belowIdeal a (Order.cof (Section a))))
        (length (Order.cof (Section a))) := by
  obtain ⟨μ,h,hmax,ht⟩ := progressive_fundamental hr hp
  rw [pointwise_cof hr hp h hmax]
  exact ⟨h,ht⟩

end InfinitaryCombinatorics.PCF
