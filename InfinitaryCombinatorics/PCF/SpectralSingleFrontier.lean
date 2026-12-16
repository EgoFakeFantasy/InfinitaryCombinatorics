import InfinitaryCombinatorics.PCF.SpectralAtomFrontier

/-!
# One fixed accumulation point

If there is only one possible restart cut, a failure witnesses
an excessive number of relative singleton traces on the original
coordinates themselves. All other labels may be arbitrary.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u v
variable {I X : Type u} {Y : Type v} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ : Set Cardinal.{u}}

/-- Either a first cohort has too many singleton traces, or there
are two *different* fixed points, the higher one already accumulated
by such singleton traces from the lower cut. -/
theorem spectral_atom_alternative
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (finite : {μ | WideTrace a μ}.Finite) (bad : ¬SpectralComplete a) :
    ∃ μ, UnpaidCut a μ ∧
      (lift.{u+1} μ < #{ν // FirstAtom a μ ν} ∨
        ∃ χ ∈ FixedFrontier a, μ < χ ∧
          ∀ ρ < χ, ∃ ν, FirstAtom a μ ν ∧ ρ < ν ∧ ν < χ) := by
  obtain ⟨μ,cut⟩ := unpaid_cut_of_incomplete hr hp finite bad
  refine ⟨μ,cut,?_⟩
  rcases lt_or_ge (lift.{u+1} μ) #{ν // FirstAtom a μ ν} with h|h
  · exact Or.inl h
  obtain ⟨X,b,_,full,_,hx,_,bad'⟩ := cut.restart hr hp h
  have hb (x) := (full x).trace.possible hr
  have step : ∃ χ, WideTrace b χ := by
    by_contra! no
    have fin : {χ | WideTrace b χ}.Finite :=
      (Set.finite_empty).subset fun χ p => (no χ p).elim
    obtain ⟨χ,cut'⟩ := unpaid_cut_of_incomplete (fun x => (hb x).1) hx fin bad'
    exact no χ cut'.1
  obtain ⟨χ,w⟩ := step
  obtain ⟨x,_,lt⟩ := w.1.2 _ w.1.1
  refine Or.inr ⟨χ,w.frontier hb hx,(full x).trace.1.trans lt,fun ρ lo => ?_⟩
  obtain ⟨y,h,l⟩ := w.1.2 ρ lo
  exact ⟨_,full y,h,l⟩

/-- Full nesting at a single possible fixed limit, bounding only
its relatively isolated first ranks. -/
theorem spectral_of_single_frontier
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (one : (FixedFrontier a).Subsingleton)
    (width : ∀ μ, WideTrace a μ → #{ν // FirstAtom a μ ν} ≤ lift.{u+1} μ) :
    HasSpectralSystem a := by
  have sub : {μ | WideTrace a μ} ⊆ FixedFrontier a :=
    fun _ h => h.frontier (possible_coordinate a hr) hp
  by_contra bad
  obtain ⟨μ,cut,alt⟩ := spectral_atom_alternative hr hp (one.finite.subset sub)
    (fun h => bad h.2)
  rcases alt with large|⟨χ,p,lt,_⟩
  · exact large.not_ge (width μ cut.1)
  exact lt.ne (one (sub cut.1) p)

end InfinitaryCombinatorics.PCF
