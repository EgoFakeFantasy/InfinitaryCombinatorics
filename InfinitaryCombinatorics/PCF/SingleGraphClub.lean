import InfinitaryCombinatorics.PCF.SinglePacketGraph

/-!
# Single height graphs in every neighborhood of a missing label

See Gitik–Schindler–Shelah, Sh:805, Theorem 2.7. No computation of
the tcf at a specified finite-row cut is assumed. This localization
of failure is not the assertion that failure can or cannot occur.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {c : Point δ → Cardinal.{u}}

/-- Given an actual witness, one may insist on any of its large
sets, and on subsequent, independently prescribed cofinal height
traces. The graph witness can be reselected within that large set.
There is no restriction on δ to the first uncountable cardinal. -/
theorem FiniteRowClub.single_graph_of_failure (hf : FiniteRowClub c μ)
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
          ∀ Z : Set (Point δ), U.Eventually Z →
          ∀ H : Point δ → Set ℕ, (U.Eventually fun i => IsCofinal (H i)) →
            ∃ (g : Point δ → ℕ) (W : Ideal (Point δ)), W.Eventually (E ∩ Z : Set (Point δ)) ∧
              SinglePacketGraph c F p W H τ g ∧
              ∀ m : ℕ, W.Eventually fun i => m ≤ g i := by
  obtain ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,_⟩ :=
    hf.prescribed_packet_of_failure hd hu hk hg hc he hw hbad hA
  refine ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,fun U hU hC hτ Z hZ H hH => ?_⟩
  have h0 (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  obtain ⟨g,W,hW,hs⟩ := hm.single_graph h0 hp hw hB hU hC hτ hmiss hZ hH
  exact ⟨g,W,hW,hs,hs.diverges hm h0 hp⟩

end InfinitaryCombinatorics.PCF
