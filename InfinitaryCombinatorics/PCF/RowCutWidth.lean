import InfinitaryCombinatorics.PCF.StationaryRowEscapes

/-!
# Width and location of a terminal escape

A terminal ultrafilter on a prescribed finite row actually represents
its true cofinality at the cardinal of the cut, with the number of
points of the trace as an inclusive width. Do not replace the size
of a trace by the cofinality of the cut for an arbitrary ultrafilter.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} [LinearOrder I] {k : I → Cardinal.{u}}
  {C : Set I} {i : I} {μ θ ν κ : Cardinal.{u}} {n : ℕ}

/-- Keep the original ultrafilter and restrict it to its own large trace.
The original tcf supplies a pseudopower representation at this cut. -/
theorem RowCutTcf.representable (h : RowCutTcf k C i n ν)
    (hk : ∀ j, ℵ₀ ≤ k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (ht : #(C ∩ Iio i : Set I) ≤ θ) (hw : θ < k i) :
    GammaRepresentable (k i) (Order.succ θ) ℵ₀ ν := by
  obtain ⟨hv,U,hU,hT,hl,hcf⟩ := h
  let T := C ∩ Iio i
  let a (j : I) := finStep (k j) (n+1)
  have hr (j) : (a j).IsRegular := finStep_regular (hk j) n
  obtain ⟨hp,htcf⟩ := restrict_tcf hr hU.isProper hv hcf hT
  refine GammaRepresentable.of_product (a := fun j : T => a j.val) hs
    (Order.succ_le_iff.mpr hw) (Order.lt_succ_iff.mpr ht) (fun j => hr j.val)
    (fun j => finStep_lt (hg j.property.2) hs _) hp (complete_aleph0 _) ?_ hv htcf
  intro ξ hξ
  obtain ⟨j,hj,hkj⟩ := hc i hi _ hξ
  apply U.subset_small (hl j hj)
  rintro _ ⟨t,rfl,hn⟩ ht'
  exact hn (hkj.trans ((hg ht').trans (lt_finStep_succ _ _)))

/-- A lower bound on the *next available* base beyond the first ω
block gives a row-dependent lower bound on the pseudopower. The
global row labels may come from outside C. -/
theorem RowEscape.lower_across_gap (h : RowEscape k C i n)
    (hm : μ.IsSingular) (hk : ∀ j, ℵ₀ ≤ k j) (hg : StrictMono k)
    (hc : ContinuousBelow k) (hi : Order.IsSuccLimit i) (hs : (k i).IsSingular)
    (ht : #(C ∩ Iio i : Set I) ≤ θ) (hw : θ < k i)
    (hb : κ < μ) (hgap : ∀ j, omegaStep (k i) ≤ k j → κ ≤ k j)
    (hrow : ∀ τ < μ, OnSupport (fun j => finStep (k j) (n+1)) C τ →
      τ ∈ range (fun j => finStep (k j) (n+1))) :
    finStep κ (n+1) ≤ ppAt (k i) θ := by
  obtain ⟨ν,htcf,hv⟩ := h.gap hm hrow
  have hΓ := htcf.representable hk hg hc hi hs ht hw
  refine le_trans ?_ (hΓ.le_pp.trans_eq (ppGammaStrict_aleph0 hs hw))
  rcases hv with hbig | ⟨j,hj,rfl⟩
  · exact ((finStep_lt hb hm _).le.trans (Order.le_succ _)).trans hbig
  exact (finStep_strictMono_base _).monotone (hgap j hj)

end InfinitaryCombinatorics.PCF
