import InfinitaryCombinatorics.PCF.SpectralRecurrence
import InfinitaryCombinatorics.PCF.SpectralContactReturns

/-!
# Recurrence on a common vertical support

For each recurrent label, demand one and the same ultrafilter witnessing
its occurrence on the prescribed vertical restriction and on all the
selected tests. This is stronger than separate membership in the
spectra of each of the tests.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {μ ν θ : Cardinal.{u}} {G : X → Set I} {Λ : Set Cardinal.{u}}

/-- A simultaneous contact on a specified restriction A, with any
prescribed finite multiplicity depending on the label. -/
def spectralContact (a : I → Cardinal.{u}) (μ : Cardinal.{u})
    (P : Set Cardinal.{u}) (W : Cardinal.{u} → Set I)
    (n : Cardinal.{u} → ℕ) (ν : Cardinal.{u}) (A : Set I) (x : Cardinal.{u}) : Prop :=
  μ < x ∧ x < ν ∧ x ∉ P ∧ ∃ F : Finset Cardinal.{u}, n x ≤ F.card ∧
    (∀ ρ ∈ F, ρ ∈ spectralDebts a μ P ∧ x < ρ ∧ ρ < ν) ∧
    OnSupport a {i | i ∈ A ∧ i ∈ W ν ∧ ∀ ρ ∈ F, i ∈ W ρ} x

/-- Unsplit refinements allow all occurrences to be realized on a
single support, including the given external restriction. -/
theorem spectralRecurrent.contact {P : Set Cardinal.{u}}
    {V W : Cardinal.{u} → Set I} {n : Cardinal.{u} → ℕ}
    {x : Cardinal.{u}} (hx : x ∈ spectralRecurrent a μ P V n ν)
    (hn : ν ∈ spectralDebts a μ P)
    (sub : ∀ ρ ∈ spectralDebts a μ P, V ρ ⊆ W ρ)
    (whole : ∀ ρ ∈ spectralDebts a μ P, UnsplitSpectrum a (V ρ))
    {A : Set I} (h : OnSupport a A x) : spectralContact a μ P W n ν A x := by
  classical
  obtain ⟨hi,lo,out,base,F,card,prev⟩ := hx
  obtain ⟨U,hu,pos,tcf⟩ := h
  have one (ρ) (p : ρ ∈ spectralDebts a μ P) (q : OnSupport a (V ρ) x) :
      U.Eventually (· ∈ (W ρ)) := by
    apply U.eventually_mono (P := (· ∈ V ρ)) _ (fun _ s => sub ρ p s)
    by_contra miss
    exact whole ρ p x q ⟨U,hu,miss,tcf⟩
  have all (G : Finset Cardinal.{u}) (s : G ⊆ F) :
      U.Eventually (fun i => ∀ ρ ∈ G, i ∈ W ρ) := by
    induction G using Finset.induction_on with
    | empty => exact U.subset_small U.empty_small fun _ e => (e (by simp)).elim
    | @insert y G _ ih =>
      have p := prev y (s (Finset.mem_insert_self _ _))
      apply U.eventually_mono (U.eventually_and (one y p.1 p.2.2.2)
        (ih (Finset.subset_insert _ _ |>.trans s)))
      intro i t ρ hρ
      rcases Finset.mem_insert.mp hρ with rfl|g
      · exact t.1
      exact t.2 ρ g
  refine ⟨hi,lo,out,F,card,fun ρ p => ⟨(prev ρ p).1,(prev ρ p).2.1,(prev ρ p).2.2.1⟩,
    U,hu,?_,tcf⟩
  exact fun e => (hu.small_iff_not_eventually _).mp e
    (U.eventually_and ((hu.small_or_compl_small _).resolve_left pos)
      (U.eventually_and (one ν hn base) (all F Subset.rfl)))

end InfinitaryCombinatorics.PCF
