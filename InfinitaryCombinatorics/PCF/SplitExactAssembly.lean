import InfinitaryCombinatorics.PCF.SplitInnerCuts

/-!
# Composing genuine cuts on the actual scales
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}

/-- A prescribed outer cut together with genuine inner cuts at
its coordinate values suffices, without replacing any scale. -/
theorem SplitScales.assemble_exact (w : SplitScales J D E π s)
    (ho : ScaleCut J f α (sectionOrd z))
    (hi : J.Eventually fun i => ScaleCut (D i) (s i) (z i) g) :
    ScaleCut (J.fubini D) (flattenScale π s f) α g := by
  classical
  constructor
  · intro y
    apply (w.cell_iff fun i x => ordinalRows (s i) (f y.val i) x < g x).mpr
    exact J.eventually_mono (J.eventually_and hi (ho.1 y)) fun i h =>
      h.1.1 ⟨f y.val i,Ordinal.ToType.mk.symm.lt_iff_lt.mp h.2⟩
  intro u hu
  have step (i) : ∃ y : Point (a i),
      ScaleCut (D i) (s i) (z i) g → LtMod (D i) u g →
        y < z i ∧ LtMod (D i) u (ordinalRows (s i) y) := by
    by_cases h : ScaleCut (D i) (s i) (z i) g ∧ LtMod (D i) u g
    · obtain ⟨y,hy⟩ := h.1.2 u h.2
      exact ⟨y.val,fun _ _ => ⟨y.property,hy⟩⟩
    exact ⟨z i,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose y hy using step
  have he : J.Eventually fun i => y i < z i ∧ LtMod (D i) u (ordinalRows (s i) (y i)) :=
    J.eventually_mono (J.eventually_and hi
      (show J.Eventually (fun i => LtMod (D i) u g) from hu))
      fun i h => hy i h.1 h.2
  have hl : LtMod J (sectionOrd y) (sectionOrd z) :=
    J.eventually_mono he fun _ h => Ordinal.ToType.mk.symm.strictMono h.1
  obtain ⟨v,hv⟩ := ho.2 _ hl
  have hf : LtMod (J.fubini D) u (sectionOrd (flattenTerm π s y)) :=
    (w.cell_iff fun i x => u x < ordinalRows (s i) (y i) x).mpr
      (J.eventually_mono he fun _ h => h.2)
  exact ⟨v,hf.trans ((w.compare y (f v.val)).mpr hv)⟩

end InfinitaryCombinatorics.PCF
