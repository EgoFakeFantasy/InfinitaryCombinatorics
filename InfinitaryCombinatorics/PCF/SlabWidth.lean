import InfinitaryCombinatorics.Invariants.Classical
import InfinitaryCombinatorics.PCF.SlabCapture

/-!
# Cofinality of the slab minima

A monotone cofinal image of the order of thresholds modulo a
Fréchet ladder has regular cofinality in [𝔟,𝔡]. The two classical
invariants are lifted from the universe of the real numbers.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I : Type u} {e : ℕ → I} {θ : Cardinal.{u}}
  {b : (I → ℕ) → Cardinal.{u}} {v : Point θ → I → ℕ}

theorem ladder_height_le (he : Function.Injective e) (g : I → ℕ) (f : ℕ → ℕ)
    (hg : Invariants.EventuallyLE (g ∘ e) f) :
    ((Ideal.finiteSet ℕ).pushforward e).Eventually fun i => g i ≤ f (Function.invFun e i) := by
  obtain ⟨n,hn⟩ := hg
  apply (Ideal.finiteSet_small_iff _).mpr
  apply (finite_lt_nat n).subset
  intro m hm
  change m < n
  refine lt_of_not_ge fun h => hm ?_
  change g (e m) ≤ f (Function.invFun e (e m))
  rw [Function.leftInverse_invFun he m]
  exact hn m h

theorem ladder_width_bounds (he : Function.Injective e)
    (hm : ∀ d g, (((Ideal.finiteSet ℕ).pushforward e).Eventually fun i => d i ≤ g i) →
      b d ≤ b g)
    (hθ : θ.IsRegular) (hs : StrictMono (b ∘ v)) (hc : ∀ d, ∃ x, b d < b (v x)) :
    lift.{u} Invariants.boundingNumber ≤ θ ∧ θ ≤ lift.{u} Invariants.dominatingNumber := by
  classical
  constructor
  · let f (x) := v x ∘ e
    have hn : ¬ ∃ g, ∀ w ∈ range f, Invariants.EventuallyLE w g := by
      rintro ⟨g,hg⟩
      obtain ⟨x,hx⟩ := hc (g ∘ Function.invFun e)
      exact hx.not_ge (hm _ _ (ladder_height_le he (v x) g (hg _ (mem_range_self _))))
    have hb : Invariants.boundingNumber ≤ #(range f) :=
      csInf_le' ⟨range f,hn,rfl⟩
    have hl : lift.{u} #(range f) ≤ #(Point θ) := by simpa using mk_range_le_lift (f := f)
    exact (lift_le.mpr hb).trans (hl.trans_eq (mk_ord_toType _))
  obtain ⟨D,hd,hD⟩ := Invariants.exists_minimum_dominating
  choose x hx using fun f : D => hc (f.val ∘ Function.invFun e)
  have hco : IsCofinal (range x) := by
    intro y
    obtain ⟨f,hf,h⟩ := hd (v y ∘ e)
    refine ⟨x ⟨f,hf⟩,mem_range_self _,(hs.lt_iff_lt.mp ?_).le⟩
    exact (hm _ _ (ladder_height_le he (v y) f h)).trans_lt (hx _)
  have hl : #(range x) ≤ lift.{u} #D := by simpa using mk_range_le_lift (f := x)
  rw [← hD]
  exact ((Ordinal.cof_toType _).trans hθ.cof_ord).symm.trans_le ((Order.cof_le hco).trans hl)

end InfinitaryCombinatorics.PCF
