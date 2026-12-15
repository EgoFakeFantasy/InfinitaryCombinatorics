import InfinitaryCombinatorics.PCF.GraphPacket

/-!
# An obstruction involving two prescribed marginals

The height ultrafilter can be prescribed independently after fixing
the recurrent cut. For countable support, including all cuts below
ω₁, it can instead be chosen inside any thinning to get a graph law.
This does not assume the tcf of an arbitrary initial segment.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {b : Point δ → Cardinal.{u}}

/-- The order of choices is club, bad label, finite sets and map;
then arbitrary actual horizontal witness; then cut; then arbitrary
height ultrafilter through the chosen heights. -/
theorem FiniteRowClub.coupling_of_failure (hf : FiniteRowClub b μ)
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
          ∃ R t, UniformPacketCut b p U R (b t) ∧
            Order.IsSuccLimit t ∧ Order.cof (Iio t) = ℵ₀ ∧ (b t).IsSingular ∧
            b t < τ ∧ τ ≤ pseudopower (b t) ∧ U.Eventually (Iio t) ∧
            (∀ D : Ideal ℕ, D.IsUltrafilterDual → D.Eventually R →
              (∀ m, D.Eventually fun n => m ≤ n) →
              ∃ W, CoupledPacket b F p U D (b t) τ W ∧
                W.Eventually (fun z => z.1 ≤ p z.1 z.2 ∧ p z.1 z.2 < t) ∧
                ∀ j < t, W.Eventually fun z => j < p z.1 z.2) ∧
            ((∃ X : Set (Point δ), X.Countable ∧ U.Eventually X) ↔
              ∀ S ⊆ R, IsCofinal S → ∃ (D : Ideal ℕ) (r : ℕ → Point δ),
                D.Eventually S ∧ GraphPacket b F p U D (b t) τ r) := by
  obtain ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,h⟩ :=
    hf.prescribed_packet_of_failure hd hu hk hg hc he hw hbad hA
  refine ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,fun U hU hC hτ => ?_⟩
  obtain ⟨R,t,_,hcut,hlim,hcf,hs,hlt,hpp,hl,hgt,_⟩ := h U hU hC hτ
  have h0 (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  refine ⟨R,t,hcut,hlim,hcf,hs,hlt,hpp,hl,fun D hd' hr htail => ?_,
    hcut.graph_iff hm h0 hp hw hB hU hC hτ⟩
  obtain ⟨W,hj⟩ := hcut.exists_coupled hm h0 hp hw hB hU hC hτ hd' hr htail
  refine ⟨W,hj,W.eventually_and (hj.ordered hm h0 hp hg hB hU hC hτ) ?_,fun j hjt => ?_⟩
  · exact W.eventually_mono hj.upper fun z hz => hg.lt_iff_lt.mp
      ((lt_finStep_succ (b (p z.1 z.2)) _).trans hz)
  have ha := hj.toSlalomCoupling.slalom (P := fun i n => n ∈ R → j < p i n) (hgt j hjt)
  rw [← hj.right] at hr
  exact W.eventually_mono (W.eventually_and ha hr) fun _ hz => hz.1 hz.2

end InfinitaryCombinatorics.PCF
