import InfinitaryCombinatorics.PCF.RawSlab

/-!
# Many genuinely mixed cofinalities on a countable grid

If no slab carries the target value, the obstruction occurs on
the *same* countable grid and cannot be explained by reading
other original rows at later stations of the presentation.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {e : ℕ → Point δ} {B : Cardinal.{u} → Set (Point δ × ℕ)}

/-- The local spectrum counts only positive finite rows over the
selected sites and discards every value of *any* original fixed
row, including the terminal one. -/
def mixedGridValues (k : Point δ → Cardinal.{u}) (e : ℕ → Point δ)
    (τ : Cardinal.{u}) : Set Cardinal.{u} :=
  {ν | ν < τ ∧ (∀ n, ν ∉ range (horizontalRow k n)) ∧
    OnSupport (rowArray k) (range e ×ˢ {n : ℕ | 0 < n}) ν}

theorem RawSlabAlternative.mixed (h : RawSlabAlternative k e B τ)
    (hδ : δ = Order.succ ℵ₀) (hg : StrictMono k) (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (ht : τ < μ)
    (hn : ¬ ∃ d, HasTrueCofinality (frame (rowArray k)
      (heightSlab ((Ideal.finiteSet ℕ).pushforward e) (fun i n => (i,n+1)) d)) (length τ)) :
    lift.{u+1} Invariants.boundingNumber ≤ #(mixedGridValues k e τ) := by
  obtain ⟨b,V,f,hs,_,θ,χ,hθ,v,hlo,_,hc,hχ,hm,hf,_,_⟩ := h.resolve_left hn
  have hc' : ℵ₀ < χ.ord.cof := by
    rw [hc]
    exact lt_of_lt_of_le (by simpa using
      (lift_lt.mpr Invariants.aleph0_lt_boundingNumber :
        lift.{u} ℵ₀ < lift.{u} Invariants.boundingNumber)) hlo
  obtain ⟨ξ,hξ,hgap⟩ := heightCut_last_gap hδ (hχ.trans_lt ht) hc' hg he
  obtain ⟨x,hx⟩ := hf.tend _ hξ
  have hmem (y) (hy : x ≤ y) : b (v y) ∈ mixedGridValues k e τ := by
    let d := v y
    have hu := hs.ultra d
    have h0 : (V d).Eventually (range e) :=
      hs.extendsSite d _ ((Ideal.finiteSet ℕ).eventually_of_forall fun m => ⟨m,rfl⟩)
    refine ⟨hs.lower d,hgap _ (hx y hy) (hf.below y),_,hu.pushforward _,?_,hs.realises d⟩
    exact (hu.pushforward _).small_iff_not_eventually _ |>.not.mpr
      (not_not.mpr ((V d).eventually_mono h0 fun i hi => ⟨hi,Nat.zero_lt_succ _⟩))
  have hco : IsCofinal (Ici x) := fun y => ⟨max x y,le_max_left x y,le_max_right x y⟩
  have hw : θ ≤ #(Ici x) := ((Ordinal.cof_toType _).trans hθ.cof_ord).symm.trans_le
    (Order.cof_le hco)
  let j : Ici x ↪ mixedGridValues k e τ :=
    ⟨fun y => ⟨b (v y.val),hmem y.val y.property⟩,fun _ _ heq =>
      Subtype.ext (hm.injective (congrArg Subtype.val heq))⟩
  have hl : lift.{u+1} #(Ici x) ≤ lift.{u} #(mixedGridValues k e τ) :=
    Cardinal.lift_mk_le'.mpr ⟨j⟩
  rw [Cardinal.lift_id'.{u,u+1}] at hl
  simpa using (Cardinal.lift_le.mpr (hlo.trans hw)).trans hl

end InfinitaryCombinatorics.PCF
