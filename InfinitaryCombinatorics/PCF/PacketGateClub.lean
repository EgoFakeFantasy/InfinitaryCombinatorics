import InfinitaryCombinatorics.PCF.PacketGateReadout
import InfinitaryCombinatorics.PCF.CoupledPacketClub

/-!
# Gitik–Schindler–Shelah 2.7: joint graph obstruction

We work only under the negation of the desired conclusion. This is
not a proof of 2.7. No tcf is assigned to an arbitrary earlier cut.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {b : Point δ → Cardinal.{u}}

/-- The order of choices is club, bad label, finite sets and map;
then arbitrary actual horizontal witness; then cut; then arbitrary
height ultrafilter through the chosen heights; finally arbitrary
readouts down to the size of a minimum site support. -/
theorem FiniteRowClub.gate_of_failure (hf : FiniteRowClub b μ)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ i, δ < b i)
    (hg : StrictMono b) (hc : ContinuousBelow b)
    (he : ∀ ξ < μ, ∃ i, ξ < b i)
    (hw : ∀ i, pseudopower (omegaStep (b i)) = Order.succ (omegaStep (b i)))
    (hbad : ¬ OmegaOneClub b μ) {A : Set (Point δ)} (hA : IsClub A) :
    ∃ E ⊆ A, IsClub E ∧ ∃ τ < μ,
      OnSupport (fun j => Order.succ (omegaStep (b j))) E τ ∧
      τ ∉ range (fun j => Order.succ (omegaStep (b j))) ∧
      ∃ B F p, JechSystem (rowArray b) B ∧ FinitePacketMap b E τ B F p ∧
        ∀ U : Ideal (Point δ), U.IsUltrafilterDual → U.Eventually E →
          HasTrueCofinality (frame (fun j => Order.succ (omegaStep (b j))) U) (length τ) →
          ∃ T ⊆ E, ℵ₀ ≤ #T ∧ U.Eventually T ∧
            (∀ S : Set (Point δ), U.Eventually S → #T ≤ #S) ∧
            ∃ R t, UniformPacketCut b p U R (b t) ∧
              Order.IsSuccLimit t ∧ Order.cof (Iio t) = ℵ₀ ∧ (b t).IsSingular ∧
              b t < τ ∧ τ ≤ pseudopower (b t) ∧ U.Eventually (Iio t) ∧
              ∀ D : Ideal ℕ, D.IsUltrafilterDual → D.Eventually R →
                (∀ m, D.Eventually fun n => m ≤ n) →
                ∃ W, CoupledPacket b F p U D (b t) τ W ∧
                  W.Eventually (fun z => z.1 ≤ p z.1 z.2 ∧ p z.1 z.2 < t) ∧
                  (∀ j < t, W.Eventually fun z => j < p z.1 z.2) ∧
                  GateRealization b B F p T τ W := by
  obtain ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,h⟩ :=
    hf.coupling_of_failure hd hu hk hg hc he hw hbad hA
  refine ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,fun U hU hC hτ => ?_⟩
  have h0 (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  have hr (i) : (Order.succ (omegaStep (b i))).IsRegular :=
    isRegular_succ ((h0 i).trans (lt_omegaStep _).le)
  obtain ⟨T,hT,hlarge,hκ,hmin⟩ := least_infinite_support hr hU hC hτ hmiss
  obtain ⟨R,t,hcut,hlim,hcf,hs,hlt,hpp,hl,hd',_⟩ := h U hU hC hτ
  refine ⟨T,hT,hκ,hlarge,hmin,R,t,hcut,hlim,hcf,hs,hlt,hpp,hl,fun D hD hR htail => ?_⟩
  obtain ⟨W,hj,hord,hgt⟩ := hd' D hD hR htail
  exact ⟨W,hj,hord,hgt,hj.gate h0 hp hB hw hU hτ hκ hlarge hmin⟩

end InfinitaryCombinatorics.PCF
