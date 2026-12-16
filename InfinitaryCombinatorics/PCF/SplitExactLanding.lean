import InfinitaryCombinatorics.PCF.SplitExactCuts

/-!
# Stationarily many simultaneous original outer and inner exact cuts
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}

/-- A single application of the stationary cut theorem to the actual
composite yields simultaneous exactness. No intersection of stationary
sets, and no post-selection splice of any scale. -/
theorem SplitScales.stationary_landing [Infinite X]
    (w : SplitScales J D E π s) (p : RowScale J f)
    (hr : ∀ x, (b x).IsRegular) (ht : τ.IsRegular)
    (hm : χ.IsSingular) (hi : #X < χ)
    (hk : ∀ ρ < χ, (J.fubini D).Eventually fun x => ρ < b x)
    (hv : ν.IsRegular) (hg : χ < ν) (hl : ν < τ) :
    PcfProject.Stationary {α : Point τ | Order.cof (Iio α) = ν ∧
      ∃ (g : X → Ordinal.{u}) (z : Section a),
        ScaleCut (J.fubini D) (flattenScale π s f) α g ∧
        (∀ ρ < χ, (J.fubini D).Eventually fun x => ρ < (g x).cof) ∧
        SplitBoundary J D s z g ∧ ScaleCut J f α (sectionOrd z) ∧
        J.Eventually fun i => ScaleCut (D i) (s i) (z i) g} := by
  letI := point_nonempty ht
  refine PcfProject.stationary_mono ?_ ((w.flatten p).stationary_cuts hr ht hm hi hk hv hg hl)
  rintro α ⟨hα,g,hg,hc⟩
  letI := Cardinal.noMaxOrder hv.aleph0_le
  obtain ⟨u⟩ := point_nonempty hv
  obtain ⟨q,_,_⟩ := fundamental hα.symm
  letI : Nonempty (Iio α) := ⟨q u⟩
  obtain ⟨z,hz⟩ := w.boundary p hg
  exact ⟨hα,g,z,hg,hc,hz,w.outer hg hz,w.inner_exact hg hz⟩

end InfinitaryCombinatorics.PCF
