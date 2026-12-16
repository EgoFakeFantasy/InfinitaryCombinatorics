import InfinitaryCombinatorics.PCF.CutTrueProfile

/-!
# Lower cofinality bounds of the flattened endpoint reach the true inner lengths
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}
  {L : Ideal X} {p : Point τ → Section b} {ρ : Cardinal.{u}}

theorem SplitScales.cof_limit (w : SplitScales J D E π s)
    (hi : J.Eventually fun i => ScaleCut (D i) (s i) (z i) g)
    (hg : ∀ ρ < χ, (J.fubini D).Eventually fun x => ρ < (g x).cof) :
    ∀ ρ < χ, J.Eventually fun i => ρ < (sectionOrd z i).cof := by
  intro ρ hρ
  have ht : J.Eventually fun i => (D i).Eventually fun x => ρ < (g x).cof :=
    hg ρ hρ
  refine J.eventually_mono (J.eventually_and w.large (J.eventually_and hi ht)) ?_
  intro i h
  rw [sectionOrd_cof]
  exact h.2.1.cof_above (w.rows i h.1) (w.inner i h.1) h.2.2

end InfinitaryCombinatorics.PCF
