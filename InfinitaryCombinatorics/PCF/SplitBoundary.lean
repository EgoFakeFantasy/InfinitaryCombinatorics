import InfinitaryCombinatorics.PCF.SplitScales

/-!
# The actual projected first-failure boundary
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}

def SplitBoundary (J : Ideal I) (D : I → Ideal X)
    (s : ∀ i, Point (a i) → Section b) (z : Section a) (g : X → Ordinal.{u}) : Prop :=
  J.Eventually fun i => ∀ t, t < z i ↔ LtMod (D i) (ordinalRows (s i) t) g

theorem SplitScales.boundary [Nonempty (Iio α)]
    (w : SplitScales J D E π s) (p : RowScale J f)
    (h : ScaleCut (J.fubini D) (flattenScale π s f) α g) :
    ∃ z, SplitBoundary J D s z g := by
  letI : Nonempty (Point τ) := ⟨α⟩
  have hl := (ExactUpper.least h).2 (ordinalRows (flattenScale π s f) α)
    fun y => (w.flatten p).ord_inc y.property
  have ht := (w.cell_iff (fun i x => g x ≤ ordinalRows (s i) (f α i) x)).mp hl
  have hstep (i) : ∃ z, i ∈ E → ((D i).Eventually fun x => g x ≤ ordinalRows (s i) (f α i) x) →
      ∀ t, t < z ↔ LtMod (D i) (ordinalRows (s i) t) g := by
    by_cases hi : i ∈ E ∧ ((D i).Eventually fun x => g x ≤ ordinalRows (s i) (f α i) x)
    · obtain ⟨z,hz⟩ := (w.rows i hi.1).first_failure (w.inner i hi.1) hi.2
      exact ⟨z,fun _ _ => hz⟩
    exact ⟨f α i,fun h h' => (hi ⟨h,h'⟩).elim⟩
  choose z hz using hstep
  exact ⟨z,J.eventually_mono (J.eventually_and w.large ht) fun i hi => hz i hi.1 hi.2⟩

theorem SplitScales.boundary_test (w : SplitScales J D E π s)
    (hz : SplitBoundary J D s z g) (u : Section a) :
    LtMod (J.fubini D) (sectionOrd (flattenTerm π s u)) g ↔
      LtMod J (sectionOrd u) (sectionOrd z) := by
  have he := w.cell_iff fun i x => ordinalRows (s i) (u i) x < g x
  constructor
  · intro h
    exact J.eventually_mono (J.eventually_and hz (he.mp h)) fun i hi =>
      Ordinal.ToType.mk.symm.strictMono ((hi.1 (u i)).mpr hi.2)
  intro h
  exact he.mpr (J.eventually_mono (J.eventually_and hz h) fun i hi =>
    (hi.1 _).mp (Ordinal.ToType.mk.symm.lt_iff_lt.mp hi.2))

end InfinitaryCombinatorics.PCF
