import InfinitaryCombinatorics.PCF.SplitCellLift

/-!
# Strictness and cofinality for the actual composite scale
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

open OrdinalProduct
variable {I X : Type u} {J : Ideal I} {D : I → Ideal X} {E : Set I} {π : X → I}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {s : ∀ i, Point (a i) → Section b} {τ ν χ : Cardinal.{u}}
  {f : Point τ → Section a} {α : Point τ} {z : Section a} {g : X → Ordinal.{u}}

theorem SplitScales.compare (w : SplitScales J D E π s) (t u : Section a) :
    LtMod (J.fubini D) (sectionOrd (flattenTerm π s t)) (sectionOrd (flattenTerm π s u)) ↔
      LtMod J (sectionOrd t) (sectionOrd u) := by
  rw [show LtMod (J.fubini D) (sectionOrd (flattenTerm π s t)) (sectionOrd (flattenTerm π s u))
        ↔ J.Eventually (fun i => LtMod (D i) (ordinalRows (s i) (t i)) (ordinalRows (s i) (u i)))
      from w.cell_iff (fun i x => ordinalRows (s i) (t i) x < ordinalRows (s i) (u i) x)]
  constructor
  · intro h
    exact J.eventually_mono (J.eventually_and w.large h) fun i hi =>
      Ordinal.ToType.mk.symm.strictMono ((w.rows i hi.1).index_lt (w.inner i hi.1) hi.2)
  intro h
  exact J.eventually_mono (J.eventually_and w.large h) fun i hi =>
    (w.rows i hi.1).ord_inc (Ordinal.ToType.mk.symm.lt_iff_lt.mp hi.2)

theorem SplitScales.flatten [Nonempty (Point τ)]
    (w : SplitScales J D E π s) (p : RowScale J f) :
    RowScale (J.fubini D) (flattenScale π s f) := by
  classical
  refine ⟨fun _ _ h => ?_,?_⟩
  · exact (J.fubini D).eventually_mono ((w.compare _ _).mpr (p.ord_inc h))
      fun _ h' => ordinalRows_lt_iff.mp h'
  intro d
  have hb (i) : ∃ t : Point (a i), i ∈ E → (D i).Eventually fun x => d x < s i t x := by
    by_cases hi : i ∈ E
    · obtain ⟨t,ht⟩ := (w.rows i hi).cofinal d
      exact ⟨t,fun _ => ht⟩
    exact ⟨f (Classical.choice ‹Nonempty (Point τ)›) i,fun h => (hi h).elim⟩
  choose t ht using hb
  obtain ⟨z,hz⟩ := p.cofinal t
  refine ⟨z,(w.cell_iff (fun i x => d x < s i (f z i) x)).mpr ?_⟩
  apply J.eventually_mono (J.eventually_and w.large hz)
  intro i hi
  exact (D i).eventually_mono ((D i).eventually_and (ht i hi.1) ((w.rows i hi.1).inc hi.2))
    fun _ h => h.1.trans h.2

end InfinitaryCombinatorics.PCF
