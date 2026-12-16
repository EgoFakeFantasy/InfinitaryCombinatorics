import InfinitaryCombinatorics.PCF.SplitOuterCut

/-!
# Gluing all potential inner failures into one global comparison
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}

/-- At a failed site take a witness against cofinality. At a successful
one take a fixed earlier term. No completeness assumption on J. -/
theorem SplitScales.inner_exact [Nonempty (Iio α)] (w : SplitScales J D E π s)
    (h : ScaleCut (J.fubini D) (flattenScale π s f) α g)
    (hz : SplitBoundary J D s z g) :
    J.Eventually fun i => ScaleCut (D i) (s i) (z i) g := by
  classical
  let y₀ : Iio α := Classical.choice ‹Nonempty (Iio α)›
  have h₀ := (w.cell_iff fun i x => ordinalRows (s i) (f y₀.val i) x < g x).mp (h.1 y₀)
  have step (i) : ∃ d : X → Ordinal.{u},
      (LtMod (D i) (ordinalRows (s i) (f y₀.val i)) g → LtMod (D i) d g) ∧
      (∀ u < z i, LtMod (D i) d (ordinalRows (s i) u) →
        ∀ v, LtMod (D i) v g → ∃ y : Iio (z i), LtMod (D i) v (ordinalRows (s i) y.val)) := by
    by_cases hp : ∀ v, LtMod (D i) v g → ∃ y : Iio (z i), LtMod (D i) v (ordinalRows (s i) y.val)
    · exact ⟨_,id,fun _ _ _ => hp⟩
    push Not at hp
    obtain ⟨v,hv,hn⟩ := hp
    exact ⟨v,fun _ => hv,fun u hu h => (hn ⟨u,hu⟩ h).elim⟩
  choose d hd using step
  have hl : LtMod (J.fubini D) (fun x => d (π x) x) g :=
    (w.cell_iff fun i x => d i x < g x).mpr
      (J.eventually_mono h₀ fun i hi => (hd i).1 hi)
  obtain ⟨y,hy⟩ := h.2 _ hl
  have hc := (w.cell_iff fun i x => d i x < ordinalRows (s i) (f y.val i) x).mp hy
  have hu := (w.boundary_test hz (f y.val)).mp (h.1 y)
  apply J.eventually_mono (J.eventually_and hz.upper (J.eventually_and hu hc))
  rintro i ⟨hb,ht,hl'⟩
  exact ⟨hb,(hd i).2 (f y.val i) (Ordinal.ToType.mk.symm.lt_iff_lt.mp ht) hl'⟩

end InfinitaryCombinatorics.PCF
