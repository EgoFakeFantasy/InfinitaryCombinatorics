import InfinitaryCombinatorics.PCF.ScaleCutAgreement

/-!
# A common landing for three independently given scales
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}

/-- The composite is auxiliary: even if the ambient scale is supplied
in advance, the very same endpoint occurs at the same outer index. -/
theorem SplitScales.common_landing [Infinite X]
    (w : SplitScales J D E π s) (p : RowScale J f)
    {v : Point τ → Section b} (p' : RowScale (J.fubini D) v)
    (hr : ∀ x, (b x).IsRegular) (ht : τ.IsRegular)
    (hm : χ.IsSingular) (hi : #X < χ)
    (hk : ∀ ρ < χ, (J.fubini D).Eventually fun x => ρ < b x)
    (hv : ν.IsRegular) (hg : χ < ν) (hl : ν < τ) :
    PcfProject.Stationary {α : Point τ | Order.cof (Iio α) = ν ∧
      ∃ (g : X → Ordinal.{u}) (z : Section a),
        ScaleCut (J.fubini D) v α g ∧
        ScaleCut (J.fubini D) (flattenScale π s f) α g ∧
        (∀ ρ < χ, (J.fubini D).Eventually fun x => ρ < (g x).cof) ∧
        SplitBoundary J D s z g ∧ ScaleCut J f α (sectionOrd z) ∧
        J.Eventually fun i => ScaleCut (D i) (s i) (z i) g} := by
  letI := point_nonempty ht
  have hω := (hv.aleph0_le.trans_lt hl)
  obtain ⟨C,hC,hc⟩ := (w.flatten p).club_cut_iff p' ht hω
  have ha := w.stationary_landing p hr ht hm hi hk hv hg hl
  refine PcfProject.stationary_mono ?_ (stationary_inter_isClub
    (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht hω) ha hC)
  rintro α ⟨⟨hα,g,z,hg,hrest⟩,hα'⟩
  exact ⟨hα,g,z,(hc α hα' g).mp hg,hg,hrest⟩

end InfinitaryCombinatorics.PCF
