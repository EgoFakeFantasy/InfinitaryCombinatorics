import InfinitaryCombinatorics.PCF.StrictHeightPullback

/-!
# Strict graph interpolations at the first uncountable length

This is still a constraint on failure in Sh:805, Theorem 2.7.
The missing label is preserved, but the site ultrafilter can change.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {c : Point δ → Cardinal.{u}}

/-- The countable carrier can be chosen before the horizontal
witness. The ranking, menu and neighborhood are all arbitrary. -/
theorem FiniteRowClub.strict_graph_of_failure (hf : FiniteRowClub c μ)
    (hδ : δ = Order.succ ℵ₀) (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < c i)
    (hg : StrictMono c) (hc : ContinuousBelow c)
    (he : ∀ ξ < μ, ∃ i, ξ < c i)
    (hw : ∀ i, pseudopower (omegaStep (c i)) = Order.succ (omegaStep (c i)))
    (hbad : ¬ OmegaOneClub c μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun j => Order.succ (omegaStep (c j))) E τ ∧
      τ ∉ range (fun j => Order.succ (omegaStep (c j))) ∧
      ∃ B F p, JechSystem (rowArray c) B ∧ FinitePacketMap c E τ B F p ∧
        ∃ T : Set (Point δ), T.Countable ∧
          ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually E →
            HasTrueCofinality (frame (fun j => Order.succ (omegaStep (c j))) U) (length τ) →
            U.Eventually T ∧ ∀ Z : Set (Point δ), U.Eventually Z →
              ∀ d : Point δ → ℕ, Set.InjOn d (Z ∩ T) →
              ∀ H : ℕ → Set ℕ, (∀ n, IsCofinal (H n)) →
                ∃ (g : ℕ → ℕ) (W : Ideal (Point δ)), StrictMono g ∧ (∀ n, g n ∈ H n) ∧
                  W.Eventually (E ∩ (Z ∩ T) : Set (Point δ)) ∧
                  SinglePacketGraph c F p W (H ∘ d) τ (g ∘ d) := by
  obtain ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,_⟩ :=
    hf.prescribed_packet_of_failure hd hu hk hg hc he hw hbad hA
  obtain ⟨t,ht'⟩ := he τ ht
  have htc : (Iio t).Countable := le_aleph0_iff_set_countable.mp
    (Order.le_of_lt_succ ((initial_small t).trans_eq hδ))
  refine ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,Iio t,htc,fun U hU hC hτ => ?_⟩
  have h0 (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  let z (i : Point δ) := (i,(0 : ℕ))
  have hr := rowArray_regular h0
  have hi (i) : #(Point δ) < rowArray c (z i) :=
    (hp i).trans ((lt_omegaStep _).trans (Order.lt_succ _))
  have hmem : U.Eventually fun i => z i ∈ B τ :=
    (hU.small_or_compl_small _).resolve_left (ultra_generator
      (a := rowArray c ∘ z) (fun i => hr (z i)) hi
      ((hB.generates _).comap z hr hi) hU hτ)
  have hT : U.Eventually (Iio t) := by
    apply U.eventually_mono hmem
    intro i hi'
    have hle : Order.succ (omegaStep (c i)) ≤ τ := (hB.generates _).le hr hi'
    exact hg.lt_iff_lt.mp (((lt_omegaStep _).trans (Order.lt_succ _)).trans_le hle |>.trans ht')
  exact ⟨hT,fun Z hZ d hi' H hh =>
    hm.strict_graph h0 hp hw hB hU hC hτ hmiss (U.eventually_and hZ hT) d hi' H hh⟩

end InfinitaryCombinatorics.PCF
