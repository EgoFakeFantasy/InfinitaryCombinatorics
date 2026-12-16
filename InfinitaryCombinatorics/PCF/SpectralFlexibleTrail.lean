import InfinitaryCombinatorics.PCF.SpectralDiagonalExit

/-!
# Trails allowing the next edge to depend on a test

A paid edge is fixed. An unpaid move is justified separately
against every unsplit test seeing its parent. Each continuation
keeps the very same endpoint.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- An endpoint can be certified recursively using any of the three
rules. Both forms of recursion strictly decrease the actual rank. -/
inductive FlexibleTrail (a : I → Cardinal.{u}) (b : X → Cardinal.{u})
    (R : X → X → Prop) (i : I) : X → Prop
  | root {y} (eq : a i = b y) : FlexibleTrail a b R i y
  | edge {y x} (step : R y x) (lt : b x < b y)
      (sub : FlexibleTrail a b R i x) : FlexibleTrail a b R i y
  | localStep {y} (f : ∀ T : Set I, UnsplitSpectrum a T → OnSupport a T (b y) → X)
      (low : ∀ T us hit, b (f T us hit) < b y)
      (seen : ∀ T us hit, OnSupport a T (b (f T us hit)))
      (sub : ∀ T us hit, FlexibleTrail a b R i (f T us hit)) :
      FlexibleTrail a b R i y

/-- All endpoints; the rows are fixed before testing any threshold. -/
def flexibleRow (a : I → Cardinal.{u}) (b : X → Cardinal.{u}) (R : X → X → Prop) (y : X) :
    Set I := {i | FlexibleTrail a b R i y}

theorem FlexibleRoute.meets (h : FlexibleRoute a b R)
    (hr : ∀ i, (a i).IsRegular) (all : ∀ ν, Possible a ν → ν ∈ range b)
    {y : X} (hy : OnSupport a S (b y)) : ∃ i ∈ S, i ∈ flexibleRow a b R y := by
  induction y using (InvImage.wf b Cardinal.lt_wf).induction generalizing S with
  | h y ih =>
    rcases h y S hy with ⟨i,t,q⟩ | unpaid | ⟨x,r,l,p⟩
    · exact ⟨i,t,FlexibleTrail.root q⟩
    · by_contra! none
      have bad (i) : ∃ T : Set I, i ∈ S → UnsplitSpectrum a T ∧ OnSupport a T (b y) ∧
          ∀ x, b x < b y → OnSupport a T (b x) → i ∉ flexibleRow a b R x := by
        by_cases hi : i ∈ S
        · by_contra! lose
          apply none i hi
          choose f low seen sub using fun T us hit => (lose T).2 us hit
          exact FlexibleTrail.localStep f low seen sub
        exact ⟨∅,fun t => (hi t).elim⟩
      choose F test using bad
      obtain ⟨ρ,l,p⟩ := unpaid F (fun i t => ⟨(test i t).1,(test i t).2.1⟩)
      have reg := ((possible_restrict_iff hr _).mpr p).1
      have live : Possible a ρ := by
        obtain ⟨U,hu,_,hc⟩ := p
        exact ⟨reg,U,hu,hc⟩
      obtain ⟨x,rfl⟩ := all _ live
      obtain ⟨i,⟨t,hit⟩,w⟩ := ih x l p
      exact (test i t).2.2 x l hit w
    obtain ⟨i,t,w⟩ := ih x l p
    exact ⟨i,t,FlexibleTrail.edge r l w⟩

end InfinitaryCombinatorics.PCF
