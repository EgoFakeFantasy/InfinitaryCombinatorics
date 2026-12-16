import InfinitaryCombinatorics.PCF.SpectralRouteSplit

/-!
# Every finite descent is paid by one common bound

Induction is on a cofinality threshold, not on a bound on path
length. It therefore works for unrestricted variation of the path
with the coordinate and does not need a countably complete ideal.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- One-step control suffices even when all levels are used at once. -/
theorem RouteControl.small (h : RouteControl a b R)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    {τ : Cardinal.{u}} (hs : (belowIdeal a τ).Small (· ∈ S)) :
    (belowIdeal a τ).Small (· ∈ (spectralExpansion a b (routeRow a b R) S)) := by
  induction τ using (wellFounded_lt : WellFounded (α := Cardinal.{u}) (· < ·)).induction
      generalizing S with
  | h τ ih =>
    rcases S.eq_empty_or_nonempty with rfl | hn
    · refine (belowIdeal a _).subset_small (belowIdeal a _).empty_small ?_
      rintro i ⟨x,⟨U,_,hu,_⟩,_⟩
      exact (hu U.empty_small).elim
    obtain ⟨μ,hm,hmax,_⟩ := support_maximum hr hp hn
    have hlt := (below_iff_onSupport hr).mp hs μ hm
    have hμ : Possible a μ := by
      have hreg := ((possible_restrict_iff hr S).mpr hm).1
      obtain ⟨U,hu,_,hc⟩ := hm
      exact ⟨hreg,U,hu,hc⟩
    obtain ⟨T,H,ht,us,hex,step⟩ := h μ hμ
    have hs' : (belowIdeal a (Order.succ μ)).Small (· ∈ S) :=
      (below_iff_onSupport hr).mpr fun ν hv => Order.lt_succ_iff.mpr (hmax ν hv)
    have hrest := ih μ hlt ((ht (S ∪ setOf H)).mp
      ((belowIdeal a _).union_small hs' hex))
    exact (belowIdeal a _).subset_small
      ((belowIdeal a _).union_small
        (below_mono a (Order.succ_le_iff.mpr hlt) _ ht.small)
        (below_mono a hlt.le _ hrest)) (route_split hr us step S)

/-- All routes together give a transfer table. -/
theorem RouteControl.table (h : RouteControl a b R) (route : SpectralRoute a b R)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (ok : ∀ y, Possible a (b y)) :
    (∀ y, Generates a (b y) (routeRow a b R y)) ∧
      SpectralTransfer a b (routeRow a b R) := by
  have bound : SpectralExpansionBound a b (routeRow a b R) := by
    intro ν hn
    obtain ⟨T,ht⟩ := progressive_generator hr hp hn
    exact ⟨T,ht,h.small hr hp ht.small⟩
  refine ⟨?_,bound.transfer hr hp ok⟩
  intro y
  obtain ⟨T,ht,ex⟩ := bound _ (ok y)
  apply generator_of_ultra hr hp ((belowIdeal a _).subset_small ex ?_)
  · intro U hu hc bad
    obtain ⟨i,e,f⟩ := route.meets (y := y)
      (show OnSupport a (routeRow a b R y)ᶜ (b y) from
        ⟨U,hu,fun sm => hu.not_small_and_compl_small _ ⟨bad,sm⟩,hc⟩)
    exact e f
  obtain ⟨_,U,hu,hc⟩ := ok y
  exact fun _ e => ⟨y,⟨U,hu,ultra_generator hr hp ht hu hc,hc⟩,e⟩

end InfinitaryCombinatorics.PCF
