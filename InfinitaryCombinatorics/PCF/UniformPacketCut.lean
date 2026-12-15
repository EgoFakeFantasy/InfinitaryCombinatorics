import InfinitaryCombinatorics.PCF.PacketInterchange

/-!
# A cut robust under common thinnings of the heights

First minimise the bound for which *every* cofinal thinning of one
set of levels returns cofinally often below the bound at almost all
sites. Quantification over the thinnings precedes the horizontal
ultrafilter quantifier. Reversing these two would require a new argument.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ χ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)} {F : ℕ → Set I}
  {p : I → ℕ → I} {U : Ideal I} {R : Set ℕ}

/-- A fixed upper cut which almost every site revisits cofinally
inside any prescribed cofinal subset. -/
def RecurrentPacket (k : I → Cardinal.{u}) (p : I → ℕ → I)
    (U : Ideal I) (R : Set ℕ) (χ : Cardinal.{u}) : Prop :=
  IsCofinal R ∧ ∀ S ⊆ R, IsCofinal S →
    U.Eventually fun i => IsCofinal {n ∈ S | rowArray k (packetCoord p i n) < χ}

/-- A true cofinality on the packet for every set of heights and
coordinate predicate which is seen cofinally at almost all sites. -/
theorem FinitePacketMap.support (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    {T : Set (I × ℕ)}
    (he : U.Eventually fun i => IsCofinal {n ∈ R | packetCoord p i n ∈ T}) :
    OnSupport (rowArray k) (packetIndex F R ∩ T) τ := by
  let H (i) := {n ∈ R | packetCoord p i n ∈ T}
  let J := rowTailIdeal U (packetCoord p) H
  obtain ⟨hj,_,ht',hs⟩ := h.tcf hk hp hw hB hu hc ht (H := H) he
  have hev : J.Eventually (packetIndex F R ∩ T : Set (I × ℕ)) := by
    apply rowTailIdeal_eventually.mpr
    apply U.eventually_mono (h.eventually hk hp hB hu hc ht)
    rintro i ⟨m,hm⟩
    exact ⟨m,fun n hn hv => ⟨mem_iUnion₂.mpr ⟨n,hv.1,p i n,(hm n hn).1,rfl⟩,hv.2⟩⟩
  obtain ⟨V,hv,hle⟩ := exists_ultrafilterDual_ideal_extending J hj
  obtain ⟨s⟩ := strict_scale_of_tcf (rowArray_regular hk) hs ht'
  exact ⟨V,hv,fun hsmall => (hv.small_iff_not_eventually _).mp hsmall (hle _ hev),
    tcf_of_scale _ ht' ((s.withLargerIdeal V hle).toScale hv.1)⟩

/-- The *same* packet map recovers a finite-row packet on every
horizontal support of the requested kind. -/
theorem FinitePacketMap.packet (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)) :
    FiniteRowPacket k C τ F := by
  refine ⟨h.finite,fun n j hj => (h.label n j hj).2,?_,fun S hs => ?_⟩
  · apply (belowIdeal _ _).subset_small (hB.generates τ).small
    intro x hx
    obtain ⟨n,_,j,hj,rfl⟩ := mem_iUnion₂.mp hx
    exact (h.label n _ hj).1
  refine (h.support hk hp hw hB hu hc ht (R := S) (T := univ) ?_).mono inter_subset_left
  apply U.eventually_of_forall
  intro i m
  obtain ⟨n,hn,hln⟩ := hs m
  exact ⟨n,⟨hn,trivial⟩,hln⟩

/-- The chosen recurrent cut makes lower thresholds avoidable on
a further thinning of any common cofinal set. No completeness of U
beyond finite intersections is needed. -/
theorem recurrentPacket_min (k : I → Cardinal.{u}) (p : I → ℕ → I)
    (hu : U.IsUltrafilterDual) :
    ∃ R χ, RecurrentPacket k p U R χ ∧
      ∀ ξ < χ, ∀ S ⊆ R, IsCofinal S → ∃ T ⊆ S, IsCofinal T ∧
        U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ T → ξ < rowArray k (packetCoord p i n) := by
  classical
  let A := {η : Cardinal.{u} | ∃ R, RecurrentPacket k p U R η}
  obtain ⟨L,hL⟩ := Cardinal.bddAbove_of_small (s := range (rowArray k))
  have hb : Order.succ L ∈ A := by
    refine ⟨univ,fun n => ⟨n,trivial,le_rfl⟩,fun S _ hs => U.eventually_of_forall ?_⟩
    intro i m
    obtain ⟨n,hn,hln⟩ := hs m
    exact ⟨n,⟨hn,Order.lt_succ_iff.mpr (hL (mem_range_self _))⟩,hln⟩
  obtain ⟨χ,⟨R,hr⟩,hmin⟩ := Cardinal.lt_wf.has_min A ⟨_,hb⟩
  refine ⟨R,χ,hr,fun ξ hξ S _ hs => ?_⟩
  have hn : ¬ RecurrentPacket k p U S ξ := fun hv => hmin ξ ⟨S,hv⟩ hξ
  unfold RecurrentPacket at hn
  have hx := not_and.mp hn hs
  push Not at hx
  obtain ⟨T,ht,ht',hne⟩ := hx
  have hsmall := (hu.small_or_compl_small _).resolve_right hne
  obtain ⟨z,hz⟩ := bounded_finStep_height ξ
  refine ⟨T,ht,ht',U.subset_small hsmall fun i hi m => ?_⟩
  by_contra hno
  apply hi
  refine ⟨max z m,fun n hn hT => ?_⟩
  exact lt_of_le_of_ne (le_of_not_gt fun h => hno ⟨n,⟨hT,h⟩,(max_le_iff.mp hn).2⟩)
    (hz n (max_le_iff.mp hn).1 (k (p i n))).symm

/-- The recurrent cut for the *given* U is a persistent pcf cut on
the same finite packets. -/
theorem FinitePacketMap.recurrent (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ)) :
    ∃ R χ, PersistentPacket k F R χ τ ∧ RecurrentPacket k p U R χ ∧
      ∀ ξ < χ, ∀ S ⊆ R, IsCofinal S → ∃ T ⊆ S, IsCofinal T ∧
        U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ T → ξ < rowArray k (packetCoord p i n) := by
  obtain ⟨R,χ,hr,hl⟩ := recurrentPacket_min k p hu
  refine ⟨R,χ,⟨hr.1,?_,?_⟩,hr,hl⟩
  · by_contra! hn
    apply hu.1.not_eventually_of_forall_not _ (hr.2 R Subset.rfl hr.1)
    intro i hi
    obtain ⟨n,⟨_,hn'⟩,_⟩ := hi 0
    exact hn'.not_ge (hn.trans zero_le)
  intro S hS hs ξ hξ
  obtain ⟨T,hT,ht',he⟩ := hl _ hξ S hS hs
  apply h.support hk hp hw hB hu hc ht
  apply U.eventually_mono (U.eventually_and (hr.2 T (hT.trans hS) ht') he)
  rintro i ⟨hi,m,hm⟩ z
  obtain ⟨n,⟨hn,hlo⟩,hln⟩ := hi (max m z)
  exact ⟨n,⟨hT hn,hm _ (max_le_iff.mp hln).1 hn,hlo⟩,(max_le_iff.mp hln).2⟩

end InfinitaryCombinatorics.PCF
