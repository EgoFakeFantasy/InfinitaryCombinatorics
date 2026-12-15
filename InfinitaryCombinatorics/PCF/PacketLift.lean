import InfinitaryCombinatorics.PCF.CountableRowGap

/-!
# One true cofinality over every free choice of packet levels

The finite-row packet may have unbounded finite widths. We do not
replace the ultrafilter on its entries by a selector.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I : Type u} {a k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {F : ℕ → Set I} {R : Set ℕ}

/-- Compactness of one tcf fibre. The directed family may be large;
the only progressive family of cardinal factors is the original one. -/
theorem directed_trace_tcf {L : Type v} [Nonempty L] (W : L → Set I)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hd : ∀ x y, ∃ z, W z ⊆ W x ∩ W y)
    (hm : ∀ x, OnSupport a (W x) τ)
    (hb : ∀ x, (belowIdeal a (Order.succ τ)).Small (W x)) :
    ∃ U : Ideal I, U.IsUltrafilterDual ∧ (∀ x, U.Eventually (W x)) ∧
      HasTrueCofinality (frame a U) (length τ) := by
  obtain ⟨w⟩ := ‹Nonempty L›
  let K := belowIdeal a τ
  let J : Ideal I := {
    Small := fun P => ∃ x, K.Small (fun i => i ∈ W x ∧ P i)
    empty_small := ⟨w,K.subset_small K.empty_small fun _ h => h.2⟩
    subset_small := by
      rintro _ _ ⟨x,hx⟩ h
      exact ⟨x,K.subset_small hx fun i hi => ⟨hi.1,h i hi.2⟩⟩
    union_small := by
      rintro _ _ ⟨x,hx⟩ ⟨y,hy⟩
      obtain ⟨z,hz⟩ := hd x y
      refine ⟨z,K.subset_small (K.union_small hx hy) fun i hi => ?_⟩
      exact hi.2.imp (fun h => ⟨(hz hi.1).1,h⟩) (fun h => ⟨(hz hi.1).2,h⟩) }
  have hj : J.IsProper := by
    rintro ⟨x,hx⟩
    exact (lt_irrefl τ) ((below_iff_onSupport hr).mp
      (K.subset_small hx (fun _ h => ⟨h,trivial⟩)) _ (hm x))
  obtain ⟨U,hu,hle⟩ := exists_ultrafilterDual_ideal_extending _ hj
  have he (x) : U.Eventually (W x) :=
    hle _ ⟨x,K.subset_small K.empty_small (fun _ h => h.2 h.1)⟩
  obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed hr hu
  have hupper := Order.lt_succ_iff.mp ((cofBelow_iff a hc _).mp
    (hb w U hu fun h => hu.not_small_and_compl_small _ ⟨h,he w⟩))
  have hlower : τ ≤ ν := by
    by_contra! h
    obtain ⟨B,hB⟩ := progressive_generator hr hp (show Possible a ν from ⟨hν,U,hu,hc⟩)
    apply ultra_generator hr hp hB hu hc
    exact hle _ ⟨w,K.subset_small (below_mono a (Order.succ_le_iff.mpr h) _ hB.small)
      (fun _ h => h.2)⟩
  exact ⟨U,hu,he,(le_antisymm hupper hlower) ▸ hc⟩

/-- Any prescribed filter base on the cofinal subsequence lifts to
a single ultrafilter over the entries, preserving both the limit
of the factors and the given true cofinality. -/
theorem PersistentPacket.lift (h : PersistentPacket k F R χ τ)
    (hf : FiniteRowPacket k C τ F)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    {P : Set (Set ℕ)} (hne : P.Nonempty)
    (hc : ∀ S ∈ P, S ⊆ R ∧ IsCofinal S)
    (hd : ∀ S ∈ P, ∀ T ∈ P, ∃ V ∈ P, V ⊆ S ∩ T) :
    ∃ U : Ideal (I × ℕ), U.IsUltrafilterDual ∧
      (∀ S ∈ P, U.Eventually (packetIndex F S)) ∧
      U.Eventually (fun p => rowArray k p < χ) ∧
      (∀ ξ < χ, U.Eventually (fun p => ξ < rowArray k p)) ∧
      HasTrueCofinality (frame (rowArray k) U) (length τ) := by
  obtain ⟨S,hS⟩ := hne
  let x : P := ⟨S,hS⟩
  let y : Iio χ := ⟨0,h.2.1⟩
  letI : Nonempty (P × Iio χ) := ⟨(x,y)⟩
  let W (p : P × Iio χ) := packetIndex F p.1.val ∩
    {q | p.2.val < rowArray k q ∧ rowArray k q < χ}
  have hdir : ∀ p q, ∃ z, W z ⊆ W p ∩ W q := by
    rintro ⟨p,i⟩ ⟨q,j⟩
    obtain ⟨V,hV,hs⟩ := hd _ p.property _ q.property
    refine ⟨(⟨V,hV⟩,⟨max i.val j.val,max_lt (show i.val < χ from i.property) (show j.val < χ from j.property)⟩),?_⟩
    intro z hz
    obtain ⟨hi,hj⟩ := max_lt_iff.mp hz.2.1
    exact ⟨⟨packetIndex_mono _ (hs.trans inter_subset_left) hz.1,hi,hz.2.2⟩,
      packetIndex_mono _ (hs.trans inter_subset_right) hz.1,hj,hz.2.2⟩
  obtain ⟨U,hu,he,ht⟩ := directed_trace_tcf W (rowArray_regular hk)
    (rowArray_progressive hk hp) hdir
    (fun p => h.2.2 _ (hc _ p.1.property).1 (hc _ p.1.property).2 _ p.2.property)
    (fun p => (belowIdeal _ _).subset_small hf.2.2.1
      (fun _ hz => packetIndex_mono F (subset_univ _) hz.1))
  exact ⟨U,hu,fun T hT => U.eventually_mono (he (⟨T,hT⟩,y)) fun _ h => h.1,
    U.eventually_mono (he (x,y)) fun _ h => h.2.2,
    fun ξ hξ => U.eventually_mono (he (x,⟨ξ,hξ⟩)) fun _ h => h.2.1,ht⟩

/-- Consequently the bad label is genuinely represented at this
one cut at ordinary countable width, without assuming that arbitrary
initial segments of the prescribed sequence have countable size. -/
theorem PersistentPacket.representable (h : PersistentPacket k F R χ τ)
    (hf : FiniteRowPacket k C τ F) (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i) :
    GammaRepresentable χ (Order.succ χ.ord.cof) ℵ₀ τ := by
  obtain ⟨hm,hcf⟩ := h.cof hf.1 hk hp
  obtain ⟨U,hu,he,hb,hl,ht⟩ := h.lift hf hk hp (P := {R}) ⟨R,rfl⟩
    (by rintro S rfl; exact ⟨Subset.rfl,h.1⟩)
    (by rintro S rfl T rfl; exact ⟨_,rfl,fun _ hs => ⟨hs,hs⟩⟩)
  have hr := rowArray_regular hk
  obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed hr hu
  have hv : τ.IsRegular := (unique_tcf _ hc ht) ▸ hν
  let T := packetIndex F R ∩ {p | rowArray k p < χ}
  have hT : U.Eventually T := U.eventually_and (he R rfl) hb
  have he' : #T ≤ χ.ord.cof := (mk_le_mk_of_subset inter_subset_left).trans
    ((le_aleph0_iff_set_countable.mpr (packetIndex_countable hf.1 R)).trans_eq hcf.symm)
  obtain ⟨hj,ht'⟩ := restrict_tcf hr hu.isProper hv ht hT
  refine GammaRepresentable.of_product (a := fun p : T => rowArray k p.val) hm
    (Order.succ_le_iff.mpr hm.cof_ord_lt) (Order.lt_succ_iff.mpr he')
    (fun p => hr p.val) (fun p => p.property.2) hj (complete_aleph0 _) ?_ hv ht'
  intro ξ hξ
  apply U.subset_small (hl ξ hξ)
  rintro _ ⟨p,rfl,hn⟩
  exact hn

/-- Fix *any* free ultrafilter on the levels containing the chosen
thinning. It is exactly the projection of an ultrafilter witnessing
the same tcf and the same limit cut on the packet. -/
theorem PersistentPacket.lift_ultra (h : PersistentPacket k F R χ τ)
    (hf : FiniteRowPacket k C τ F) (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    {D : Ideal ℕ} (hd : D.IsUltrafilterDual) (he : D.Eventually R)
    (htail : ∀ m, D.Eventually fun n => m ≤ n) :
    ∃ U : Ideal (I × ℕ), U.IsUltrafilterDual ∧
      (∀ S : Set ℕ, U.Eventually (packetIndex F S) ↔ D.Eventually S) ∧
      U.Eventually (fun p => rowArray k p < χ) ∧
      (∀ ξ < χ, U.Eventually (fun p => ξ < rowArray k p)) ∧
      HasTrueCofinality (frame (rowArray k) U) (length τ) := by
  let P := {S : Set ℕ | S ⊆ R ∧ D.Eventually S}
  have hc : ∀ S ∈ P, S ⊆ R ∧ IsCofinal S := by
    refine fun S hs => ⟨hs.1,fun m => ?_⟩
    by_contra hn
    exact hd.isProper.not_eventually_of_forall_not (fun n h => hn ⟨n,h⟩)
      (D.eventually_and hs.2 (htail m))
  obtain ⟨U,hu,hS,hb,hl,ht⟩ := h.lift hf hk hp (P := P) ⟨R,Subset.rfl,he⟩ hc
    (fun S hs T ht => ⟨S ∩ T,⟨inter_subset_left.trans hs.1,D.eventually_and hs.2 ht.2⟩,Subset.rfl⟩)
  have up (S : Set ℕ) (hs : D.Eventually S) : U.Eventually (packetIndex F S) :=
    U.eventually_mono (hS (S ∩ R) ⟨inter_subset_right,D.eventually_and hs he⟩)
      fun _ hx => packetIndex_mono F inter_subset_left hx
  refine ⟨U,hu,fun S => ⟨?_,up S⟩,hb,hl,ht⟩
  intro hlarge
  by_contra hn
  have hsmall := (hd.small_or_compl_small S).resolve_right hn
  have hcompl : D.Eventually (Sᶜ : Set ℕ) :=
    D.subset_small hsmall fun _ hn' => Classical.byContradiction hn'
  apply hu.isProper.not_eventually_of_forall_not _ (U.eventually_and hlarge (up _ hcompl))
  rintro p ⟨hp₁,hp₂⟩
  obtain ⟨n,hn,i,_,rfl⟩ := mem_iUnion₂.mp hp₁
  obtain ⟨m,hm,j,_,hmn⟩ := mem_iUnion₂.mp hp₂
  have hmn' : m = n := Nat.succ.inj (congrArg Prod.snd hmn)
  exact hm (hmn'.symm ▸ hn)

end InfinitaryCombinatorics.PCF
