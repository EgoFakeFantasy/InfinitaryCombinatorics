import InfinitaryCombinatorics.PCF.SparseDomination

/-!
# Universal families for sparse ultraproducts

Compactness of the ultrafilter space acts **after** fixing the
support, not before. In contrast with the progressive universal-family
theorem the ambient labels may form an arbitrarily large family.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I K : Type u} {a : I → Cardinal.{u}} {μ δ : Cardinal.{u}} {d : K → Section a}

/-- The family is fixed before all the sparse ultraproducts. We
only test ultrafilters above the bounded ideal and carried by a
support of size strictly below δ. -/
def SparseUniversal (a : I → Cardinal.{u}) (δ μ : Cardinal.{u}) (d : K → Section a) : Prop :=
  ∀ U : Ideal I, U.IsUltrafilterDual → (∀ ξ < μ, U.Eventually fun i => ξ < a i) →
    (∃ S : Set I, #S < δ ∧ U.Eventually (· ∈ S)) → (frame a U).IsCofinalFamily d

/-- Exact finite subcover test, including supports bounded in the labels. -/
theorem sparseUniversal_iff (hμ : 0 < μ) :
    SparseUniversal a δ μ d ↔
      ∀ S : Set I, #S < δ → ∀ v : Section a, ∃ F : Finset K, ∃ ξ < μ,
        ∀ i ∈ S, ξ < a i → ∃ k ∈ F, v i ≤ d k i := by
  classical
  constructor
  · intro h S hS v
    let J := (boundedTags a hμ).extendBy (fun i => i ∉ S)
    let P (k : K) (i : I) := v i ≤ d k i
    by_contra hn
    have hf (s : Finset K) : (J.extendBy (finitePredicateUnion P s)).IsProper := by
      rw [Ideal.extendBy_isProper_iff_not_eventually]
      rintro ⟨T,⟨ξ,hξ,hb⟩,hs⟩
      apply hn
      refine ⟨s,ξ,hξ,fun i hi ha => ?_⟩
      by_contra h'
      exact (hs i h').elim (fun ht => ha.not_ge (hb i ht)) (fun he => he hi)
    obtain ⟨U,hu,hle,hnc⟩ := exists_ultrafilterDual_ideal_extending_family J P hf
    have ht (ξ) (hξ : ξ < μ) : U.Eventually fun i => ξ < a i :=
      hle _ ⟨_,⟨ξ,hξ,fun _ hi => le_of_not_gt hi⟩,fun _ hi => Or.inl hi⟩
    have hs : U.Eventually (· ∈ S) :=
      hle _ ⟨_,(boundedTags a hμ).empty_small,fun _ hi => Or.inr hi⟩
    obtain ⟨k,hk⟩ := h U hu ht ⟨S,hS,hs⟩ v
    exact (hu.small_iff_not_eventually _).mp (hnc k) hk
  · rintro h U hu ht ⟨S,hS,hs⟩ v
    change Section a at v
    obtain ⟨F,ξ,hξ,hF⟩ := h S hS v
    have hc : U.Eventually (finitePredicateUnion (fun k i => v i ≤ d k i) F) :=
      U.eventually_mono (U.eventually_and hs (ht ξ hξ)) fun i hi => hF _ hi.1 hi.2
    obtain ⟨k,_,hk⟩ := hu.exists_eventually_of_finset_cover F hc
    exact ⟨k,hk⟩

/-- Finite maxima suffice to recover strict domination. -/
theorem SparseUniversal.dominating (h : SparseUniversal a δ μ d)
    (hm : 0 < μ) (hr : ∀ i, (a i).IsRegular) [Infinite K] :
    ∃ D : Set (Section a), #D ≤ #K ∧ SparseDominating a δ μ D := by
  classical
  let F (s : Finset K) : Section a := fun i =>
    if h : s.Nonempty then s.sup' h (fun k => d k i) else Ordinal.ToType.mk ⟨0,(hr i).ord_pos⟩
  refine ⟨range F,mk_range_le.trans_eq (mk_finset_of_infinite _),fun S hs v => ?_⟩
  have ex (i : I) : ∃ x : Point (a i), v i < x := by
    letI := Cardinal.noMaxOrder (hr i).aleph0_le
    exact exists_gt _
  choose w hw using ex
  obtain ⟨s,ξ,hξ,hb⟩ := (sparseUniversal_iff hm).mp h S hs w
  refine ⟨F s,mem_range_self s,ξ,hξ,fun i hi ha _ => ?_⟩
  obtain ⟨k,hk,hle⟩ := hb _ hi ha
  have hn : s.Nonempty := ⟨k,hk⟩
  simp only [F,dif_pos hn]
  exact (hw i).trans_le (hle.trans (Finset.le_sup' (fun k => d k i) hk))

theorem SparseTail.universal {d : Point (Order.succ μ) → Section a}
    (h : SparseTail a δ μ d) (hm : ℵ₀ ≤ μ) (ha : ∀ i, a i < μ) :
    SparseUniversal a δ μ d := by
  classical
  letI := Cardinal.noMaxOrder (hm.trans (Order.le_succ _))
  apply (sparseUniversal_iff (aleph0_pos.trans_le hm)).mpr
  intro S hs v
  obtain ⟨k,hk⟩ := h S hs v
  obtain ⟨t,ht⟩ := exists_gt k
  obtain ⟨ξ,hξ,hb⟩ := hk _ ht
  exact ⟨{t},ξ,hξ,fun i hi hx => ⟨t,by simp,(hb i hi hx (ha i)).le⟩⟩

/-- Under SSH the tails condition is exactly the successor-tcf test
on a small support. The ambient product need not be progressive. -/
theorem ShelahStrong.sparse_tcf_iff (h : ShelahStrong.{u}) (hm : μ.IsSingular)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, a i < μ) {U : Ideal I}
    (hu : U.IsUltrafilterDual) {S : Set I}
    (hs : #S < μ) (hp : ∀ i ∈ S, #S < a i) (he : U.Eventually (· ∈ S)) :
    HasTrueCofinality (frame a U) (length (Order.succ μ)) ↔
      ∀ ξ < μ, U.Eventually fun i => ξ < a i := by
  have ht := isRegular_succ hm.aleph0_le
  constructor
  · intro htcf ξ hξ
    by_contra hn
    let T := {i | i ∈ S ∧ ¬ ξ < a i}
    have hT : U.Eventually (· ∈ T) :=
      U.eventually_and he ((hu.eventually_or_eventually_not _).resolve_left hn)
    obtain ⟨hk,hk'⟩ := restrict_tcf hr hu.isProper ht htcf hT
    have hle := h.possible_le_succ (fun i : T => hr i.val)
      (fun i => (mk_le_mk_of_subset (show T ⊆ S from fun _ hi => hi.1)).trans_lt
        (hp i.val i.property.1))
      (fun i => le_of_not_gt i.property.2)
      (possible_of_tcf (fun _ => hr _) hk ht hk')
    exact (Order.succ_lt_succ hξ).not_ge hle
  intro htail
  have hk : (U.restrictAlong (Subtype.val : S → I)).IsProper := by
    intro hn
    exact hu.isProper (U.subset_small (U.union_small hn he) fun i _ =>
      or_iff_not_imp_right.mpr fun hx => ⟨⟨i,not_not.mp hx⟩,rfl,trivial⟩)
  apply (tcf_iff_restrict hr hu.isProper ht he).mpr
  refine h.tcf_of_tails hm hs (fun i => hr i.val) (fun i => ha i.val) hk ?_
  intro ξ hξ
  apply U.subset_small (htail ξ hξ)
  rintro _ ⟨i,rfl,hi⟩
  exact hi

/-- The ordinary universal-family quantifiers, restricted exactly
to small supports. No uniform choice of a support is imposed. -/
theorem ShelahStrong.sparseUniversal_iff (h : ShelahStrong.{u}) (hm : μ.IsSingular)
    (hr : ∀ i, (a i).IsRegular) (ha : ∀ i, a i < μ)
    (hl : ∀ i, δ ≤ a i) (hd : δ ≤ μ) :
    SparseUniversal a δ μ d ↔ ∀ U : Ideal I, U.IsUltrafilterDual →
      (∃ S : Set I, #S < δ ∧ U.Eventually (· ∈ S)) →
      HasTrueCofinality (frame a U) (length (Order.succ μ)) →
      (frame a U).IsCofinalFamily d := by
  constructor
  · rintro hd' U hu ⟨S,hs,he⟩ ht
    exact hd' U hu ((h.sparse_tcf_iff hm hr ha hu (hs.trans_le hd)
      (fun i _ => hs.trans_le (hl i)) he).mp ht) ⟨S,hs,he⟩
  rintro hd' U hu ht ⟨S,hs,he⟩
  exact hd' U hu ⟨S,hs,he⟩ ((h.sparse_tcf_iff hm hr ha hu (hs.trans_le hd)
    (fun i _ => hs.trans_le (hl i)) he).mpr ht)

end InfinitaryCombinatorics.PCF
