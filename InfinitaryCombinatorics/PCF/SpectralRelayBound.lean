import InfinitaryCombinatorics.PCF.SpectralRelay

/-!
# Combining the charges on each old rank

The bound is taken modulo the threshold of the old rank. It
need not be pointwise on any particular original coordinate.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y Z : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ D : Set Cardinal.{u}}

/-- First combine all the new sections at each old rank using the
light incidence, then all resulting sections on the original product. -/
theorem LightIncidence.relay_bound (light : LightIncidence b C)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hb : ∀ x, Possible a (b x)) (inj : Function.Injective b)
    (sep : SeparatedRanks b) (v : Y → Section a) :
    ∃ F : Section a, ∀ y x, x ∈ C y →
      (belowIdeal a (b x)).Eventually fun i => v y i < F i := by
  choose H hH using fun x => progressive_directed hr hp (b x) {y // x ∈ C y}
    (light x) (fun y => v y.val)
  change X → Section a at H
  obtain ⟨F,hF⟩ := sep.bound hr hp inj hb H
  refine ⟨F,fun y x p => ?_⟩
  exact (belowIdeal a _).eventually_mono
    ((belowIdeal a _).eventually_and (hH x ⟨y,p⟩) (hF x))
    fun _ s => s.1.1.trans_lt s.2

/-- Positivity at the old rank is unchanged by this estimate. -/
theorem OnSupport.relay_mono {g z F : Section a}
    (h : OnSupport a {i | g i < z i} ν)
    (ev : (belowIdeal a ν).Eventually fun i => z i < F i) :
    OnSupport a {i | g i < F i} ν := by
  obtain ⟨U,hu,hp,hc⟩ := h
  refine ⟨U,hu,fun sm => hp ?_,hc⟩
  exact U.subset_small (U.union_small sm (positive_threshold a hu hc le_rfl _ ev))
    fun _ p => or_iff_not_imp_right.mpr fun e => lt_trans p (not_not.mp e)

end InfinitaryCombinatorics.PCF
