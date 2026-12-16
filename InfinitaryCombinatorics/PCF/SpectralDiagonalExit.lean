import InfinitaryCombinatorics.PCF.SpectralTerminalWidth
import InfinitaryCombinatorics.PCF.SpectralRouteTail

/-!
# Exits detected by a diagonal family of tests

The unsplit test may vary with the coordinate. One lower value
must be supported on precisely the coordinates that can see it
through their own tests.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- A successful exit need not have one child visible in all tests. -/
def DiagonalExit (a : I → Cardinal.{u}) (S : Set I) (ν : Cardinal.{u}) : Prop :=
  ∀ F : I → Set I, (∀ i ∈ S, UnsplitSpectrum a (F i) ∧ OnSupport a (F i) ν) →
    ∃ ρ < ν, OnSupport a {i ∈ S | OnSupport a (F i) ρ} ρ

theorem DiagonalExit.mono (h : DiagonalExit a S ν) (sub : S ⊆ T) :
    DiagonalExit a T ν := by
  intro F hit
  obtain ⟨ρ,l,p⟩ := h F (fun i hi => hit i (sub hi))
  exact ⟨ρ,l,p.mono fun _ t => ⟨sub t.1,t.2⟩⟩

/-- No cardinal bound on the family of all tests, or on the number
of different top ranks using this terminal limit. -/
theorem TerminalTrace.exit (h : TerminalTrace a S μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (cf : #S < μ.ord.cof) : DiagonalExit a S ν := by
  intro F hit
  obtain ⟨θ,l,p⟩ := h.cover hr hp cf (fun i hi => (hit i hi).1)
    (fun i hi => (hit i hi).2)
  obtain ⟨ρ,t,u,vis⟩ := h.2.2.2.2.2 θ l
  exact ⟨ρ,u.trans h.2.1,vis.mono fun _ z => ⟨z,p ρ vis t _ z⟩⟩

/-- Paid incidences are required only when the diagonal exit fails. -/
def FlexibleRoute (a : I → Cardinal.{u}) (b : X → Cardinal.{u}) (R : X → X → Prop) : Prop :=
  ∀ y S, OnSupport a S (b y) → (∃ i ∈ S, a i = b y) ∨ DiagonalExit a S (b y) ∨
    ∃ x, R y x ∧ b x < b y ∧ OnSupport a S (b x)

end InfinitaryCombinatorics.PCF
