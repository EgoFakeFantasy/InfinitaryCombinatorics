import InfinitaryCombinatorics.PCF.SpectralRelayAtoms

/-!
# Assembling all exceptional cuts simultaneously

The same label cannot be born at two different cuts. Thus every
old label pays its relay costs at a single cut, with no restriction
on the total number of cuts.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y Z : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ D : Set Cardinal.{u}}

/-- Every atom needed in the exceptional relays. -/
def wideAtoms (a : I → Cardinal.{u}) : Set Cardinal.{u} :=
  {ν | ∃ μ, WideTrace a μ ∧ FirstAtom a μ ν}

/-- All first ranks at the exceptional cuts. -/
def wideRanks (a : I → Cardinal.{u}) : Set Cardinal.{u} :=
  {ν | ∃ μ, WideTrace a μ ∧ FirstTrace a μ ν}

theorem relay_of_first_relays
    (rows : ∀ μ, WideTrace a μ →
      LabelRelay a {ν | FirstAtom a μ ν} {ν | FirstTrace a μ ν}) :
    LabelRelay a (wideAtoms a) (wideRanks a) := by
  classical
  let W := {μ | WideTrace a μ}
  choose E hit cost using fun μ : W => rows _ μ.property
  let F (θ ν : Cardinal.{u}) := ∃ μ : W,
    FirstAtom a μ.val θ ∧ FirstTrace a μ.val ν ∧ E μ θ ν
  refine ⟨F,?_,?_⟩
  · rintro ν ⟨μ,h,birth⟩ S onS
    obtain ⟨θ,s,p,old⟩ := hit ⟨μ,h⟩ ν birth S onS
    exact ⟨θ,⟨μ,h,s⟩,⟨⟨μ,h⟩,s,birth,p⟩,old⟩
  rintro θ ⟨μ,h,p⟩
  let z : W := ⟨μ,h⟩
  refine (mk_le_mk_of_subset ?_).trans_lt (cost z θ p)
  rintro ν ⟨_,w,atom,birth,e⟩
  have eq : w = z := Subtype.ext (atom.trace.unique p.trace)
  subst w
  exact ⟨birth,e⟩

/-- First atoms have light generators across all exceptional cuts. -/
theorem wideAtoms.light (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (width : ∀ μ, WideTrace a μ → #{ν // FirstAtom a μ ν} ≤ lift.{u+1} μ) :
    LightBook a (wideAtoms a) := by
  apply light_book_of_first_parts hr hp
  · rintro ν ⟨μ,_,p⟩
    exact p.trace.possible hr
  intro μ h
  by_cases p : WideTrace a μ
  · apply le_trans _ (width μ p)
    apply mk_le_mk_of_subset
    rintro ν ⟨⟨χ,_,atom⟩,trace⟩
    exact atom.trace.unique trace ▸ atom
  apply le_trans _ (le_of_not_gt (show ¬ lift.{u+1} μ < #{ν // FirstTrace a μ ν}
    from fun e => p ⟨h,e⟩))
  exact mk_le_mk_of_subset (fun _ t => t.2)

end InfinitaryCombinatorics.PCF
