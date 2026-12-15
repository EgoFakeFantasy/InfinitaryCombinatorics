import InfinitaryCombinatorics.PCF.PacketGraphWindow
import InfinitaryCombinatorics.PCF.PacketSiteClub

/-!
# Countable graph sums at a missing ω+1 label

This is a consequence of failure in the setting of Sh:805, Theorem
2.7, not an assertion that failure is possible or ruled out.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {k a : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}
  {H : I → Set ℕ} {g : I → ℕ} {f : X → I → ℕ} {V : Ideal X} {b : X → Cardinal.{u}}

/-- The inner values are actual true cofinalities over the initially
specified horizontal ultrafilter, not just numbers from a larger spectrum. -/
theorem PacketGraphSum.graph_product (hs : PacketGraphSum k F p U H g τ f V b)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hu : U.IsUltrafilterDual) (x : X) :
    HasTrueCofinality (frame (fun i => finStep (k (p i (f x i))) (f x i + 1)) U)
      (length (b x)) := by
  let r (i : I) := packetCoord p i (f x i)
  have hr := rowArray_regular hk
  obtain ⟨ν,hν,hc⟩ := ultra_tcf_indexed (fun i => hr (r i)) hu
  have hf (z) : #{i | r i = z} < rowArray k z := by
    apply (mk_set_le _).trans_lt
    rcases z with ⟨i,_|n⟩
    · exact (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp i).trans (lt_finStep_succ _ n)
  have h' := tcf_pushforward_of_small_fibres r (fun _ => rfl) hr hf hu.1 hν hc
  exact unique_tcf _ h' (hs.graph x).2 ▸ hc

/-- A countably supported witness of a non-coordinate label is
automatically countably incomplete. -/
theorem HasHeightEscape.of_countable {T : Set I} (hc : T.Countable)
    (he : U.Eventually T) (hr : ∀ i, (a i).IsRegular) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame a U) (length τ)) (hτ : τ ∉ range a) :
    HasHeightEscape U := by
  classical
  letI := hc.to_subtype
  obtain ⟨e,hi⟩ := Countable.exists_injective_nat T
  let d (i : I) := if h : i ∈ T then e ⟨i,h⟩ else 0
  refine ⟨d,fun n => ?_⟩
  by_contra hn
  have hl : U.Eventually fun i => d i < n :=
    U.subset_small ((hu.small_or_compl_small (fun i => n ≤ d i)).resolve_right hn)
      fun i h => le_of_not_gt h
  let S := Subtype.val '' (e ⁻¹' Iio n)
  have hs : U.Eventually S := by
    apply U.eventually_mono (U.eventually_and he hl)
    rintro i ⟨h,h'⟩
    have hi' : i ∈ T := h
    unfold d at h'
    rw [dif_pos hi'] at h'
    exact ⟨⟨i,hi'⟩,h',rfl⟩
  have ho : OnSupport a S τ :=
    ⟨U,hu,fun h => hu.not_small_and_compl_small _ ⟨h,hs⟩,ht⟩
  have hfin : S.Finite := ((finite_lt_nat n).preimage hi.injOn).image _
  letI := hfin.to_subtype
  obtain ⟨z,hz⟩ := (finite_possible_iff _ (fun x : S => hr x.val) _).mp
    ((possible_restrict_iff hr S).mpr ho)
  exact hτ ⟨z.val,hz⟩

variable {δ μ : Cardinal.{u}} {c : Point δ → Cardinal.{u}}

/-- The club, label and packet are common to every true witness and
every subsequent choice of the surviving heights and lower bound. -/
theorem FiniteRowClub.graph_sums_of_failure (hf : FiniteRowClub c μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < c i)
    (hg : StrictMono c) (hc : ContinuousBelow c)
    (he : ∀ ξ < μ, ∃ i, ξ < c i)
    (hw : ∀ i, pseudopower (omegaStep (c i)) = Order.succ (omegaStep (c i)))
    (hbad : ¬ OmegaOneClub c μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun j => Order.succ (omegaStep (c j))) E τ ∧
      τ ∉ range (fun j => Order.succ (omegaStep (c j))) ∧
      ∃ B F p, JechSystem (rowArray c) B ∧ FinitePacketMap c E τ B F p ∧
        ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually E →
          HasTrueCofinality (frame (fun j => Order.succ (omegaStep (c j))) U) (length τ) →
          ∀ H : Point δ → Set ℕ, (U.Eventually fun i => IsCofinal (H i)) →
            ∀ g : Point δ → ℕ, ∃ (Y : Type u) (f : Y → Point δ → ℕ)
              (V : Ideal Y) (b : Y → Cardinal.{u}),
              PacketGraphSum c F p U H g τ f V b ∧
              ((∃ G : Point δ → ℕ, ∀ y, U.Eventually fun i => f y i ≤ G i) ↔
                HasHeightEscape U) ∧
              (δ = Order.succ ℵ₀ →
                ∃ G : Point δ → ℕ, ∀ y, U.Eventually fun i => f y i ≤ G i) := by
  obtain ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,h⟩ :=
    hf.prescribed_packet_of_failure hd hu hk hg hc he hw hbad hA
  refine ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,fun U hU hC hτ H hH g => ?_⟩
  have h0 (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  obtain ⟨Y,f,V,b,hs⟩ := hm.graph_sum h0 hp hw hB hU hC hτ hH g
  refine ⟨Y,f,V,b,hs,hs.window_iff hm h0 hU,fun hδ => ?_⟩
  obtain ⟨_,t,_,_,_,_,_,_,_,hl,_⟩ := h U hU hC hτ
  have ht' : (Iio t).Countable := le_aleph0_iff_set_countable.mp
    (Order.le_of_lt_succ ((initial_small t).trans_eq hδ))
  exact (hs.window_iff hm h0 hU).mpr (HasHeightEscape.of_countable ht' hl
    (fun i => isRegular_succ ((h0 i).trans (lt_omegaStep _).le)) hU hτ hmiss)

end InfinitaryCombinatorics.PCF
