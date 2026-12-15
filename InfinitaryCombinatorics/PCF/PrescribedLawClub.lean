import InfinitaryCombinatorics.PCF.PrescribedLaw

/-!
# The height escape at the first uncountable length

Under failure in Gitik–Schindler–Shelah, Theorem 2.7, specify an
actual site ultrafilter U reading the bad terminal label, *then*
choose any rule P for admissible graphs. Either high admissible
graphs all succeed on U, or an entire cut, with repeated ordinary
pp representations, opens between the original labels. This is
an obstruction and not a proof of the unconditional club conclusion.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {δ μ : Cardinal.{u}} {c : Point δ → Cardinal.{u}}

/-- The cut χ in the obstruction need not be an original site.
If χ is singular, the scale at τ is for the bounded ideal on the
very same increasing list of true graph values. If χ is regular
we retain all its countable captures, not an asserted scale. -/
theorem FiniteRowClub.law_escape_of_failure (hf : FiniteRowClub c μ)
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
            U.Eventually T ∧ ∃ θ, ℵ₀ < θ ∧ HeightCofinality U θ ∧
              ∀ P : (Point δ → ℕ) → Prop, HeightCone U P (JointHeightValue c F p U τ) ∨
                ∃ f b, RisingSpectrum (rowArray c) (fun i n => (i,n+1)) U P ℵ₀ θ τ f b ∧
                  ∃ χ, χ.ord.cof = θ ∧ χ ≤ τ ∧ Factors b χ ∧
                    ((χ = θ ∧ Order.IsSuccLimit χ) ∨
                      (θ < χ ∧ χ.IsSingular ∧ χ < τ ∧ HasTrueCofinality
                        (frame b (SetIdeal.ofFilter Filter.atTop)) (length τ))) ∧
                    ∃ ξ < χ, (∀ ν, ξ < ν → ν < χ → ∀ n, ν ∉ range (horizontalRow c n)) ∧
                      ∀ S : Set (Point θ), IsCofinal S →
                        ∀ ζ < χ, ∃ ν, max ξ ζ < ν ∧ ν < χ ∧ ν.IsSingular ∧ ν.ord.cof = ℵ₀ ∧
                          FactorLimit (fun y : S => b y.val) ν ∧
                            Represented ν ℵ₀ τ ∧ τ ≤ pseudopower ν := by
  obtain ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,T,hT,hh⟩ :=
    hf.strict_graph_of_failure hδ hd hu hk hg hc he hw hbad hA
  refine ⟨E,hE,he',τ,ht,hactual,hmiss,B,F,p,hB,hm,T,hT,fun U hU hC hτ => ?_⟩
  have hz := (hh U hU hC hτ).1
  have h0 (i) := (hu.trans (hk i)).le
  have hp (i) := (mk_ord_toType δ).trans_lt (hk i)
  obtain ⟨θ,hθ⟩ := heightCofinality_exists hU
  have ht' := hθ.uncountable hU (HasHeightEscape.of_countable hT hz
    (fun i => isRegular_succ ((h0 i).trans (lt_omegaStep _).le)) hU hτ hmiss)
  refine ⟨hz,θ,ht',hθ,fun P => ?_⟩
  rcases hm.prescribed_law h0 hp hw hB hU hC hτ hθ le_rfl hz
      (le_aleph0_iff_set_countable.mpr hT) h0 P with ok | ⟨f,b,h⟩
  · exact Or.inl ok
  obtain ⟨χ,hc',hle,hs,hl⟩ := h.limit hθ.regular
  have hu' := ht'.trans_eq hc'.symm
  obtain ⟨ξ,hξ,hg'⟩ := heightCut_last_gap hδ (hle.trans_lt ht) hu' hg he
  exact Or.inr ⟨f,b,h,χ,hc',hle,hs,hl,ξ,hξ,hg',fun _ hS _ hζ =>
    h.countable_cuts hu' hs hS _ (max_lt hξ hζ)⟩

end InfinitaryCombinatorics.PCF
