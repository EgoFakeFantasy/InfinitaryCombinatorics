import Formalizations.CHBracket.HullOrdinals
import Formalizations.CHBracket.FiniteColors

/-!
# A single model for up to κ names, with all nonzero conditions

Choose a source after the names, but before the conditions. The
palettes may vary with the names. The index order of the resulting
Boolean calculation is the ordinal j(κ) of that very source.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

open Reflection InfinitaryCombinatorics.Forcing
variable [OrderBot (Stage κ)]

/-- The closure conditions used by the local Boolean proof. -/
def Ready (M : Hull κ) : Prop :=
  M.Prepared ∧ M.Basic ∧ M.Replacements ∧ M.Levels ∧ M.Signals ∧ M.EdgeMap ∧
  M.Logic ∧ M.Requests ∧ M.ClosedEvents ∧ M.Incidences ∧ M.Targets ∧ M.Arrays ∧
  M.Codes ∧ M.FiniteLists

theorem ready [HasHulls κ] (M : Hull κ) : ∀ᶠ N in fine M.inaccessible, Ready N := by
  filter_upwards [M.prepared,M.basic,M.replacements,M.levels,M.signals,M.edgeMap,M.logic,
    M.requests,M.closedEvents,M.incidences,M.targets,M.arrays,M.codes,M.finiteLists]
    with N a b c d e f g h i j k l m n
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n⟩

def TwoAt {Y : Type} (v : ColorName (Stage κ) (B κ) Y) : Prop :=
  ∀ b : B κ, b ≠ ⊥ → ∃ d ≤ b, d ≠ ⊥ ∧ ∃ u : SelectionName (Stage κ) (B κ),
    ∃ c e : Y, ∀ α β, α ≠ β → ∀ i j,
      d ⊓ u.cell α i ⊓ u.cell β j ≤ v.cell i j c ⊔ v.cell i j e

theorem Ready.two [HasHulls κ] {M : Hull κ} (r : Ready M)
    {Y : Type} [Finite Y] [Nonempty Y] (v : ColorName (Stage κ) (B κ) Y)
    (t : ∀ y, M.Grid (fun i j => v.cell i j y)) : TwoAt v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_⟩ := r
  exact M.two_local v t

namespace Supply
variable {L : World → Prop}

theorem shared (h : Supply κ L) {a : Z} (u : Light κ a) {I : Type} (size : #I ≤ κ)
    {Y : I → Type} [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)]
    (v : ∀ i, ColorName (Stage κ) (B κ) (Y i)) :
    ∃ P : Realized κ, a ∈ P.S.W.U ∧ L P.S.W ∧ Ready P.hull ∧
      P.stage P.hull.first = K κ ∧
      (∀ i y, P.hull.Grid (fun x z => (v i).cell x z y)) ∧ ∀ i, TwoAt (v i) := by
  have := h.sectionNine.hasHulls
  obtain ⟨M⟩ := h.sectionNine.hasHulls.witness
  have tests : ∀ᶠ N in fine h.1, ∀ i y, N.Grid (fun x z => (v i).cell x z y) :=
    fine_all h.1 size fun i => fine_all h.1 ((mk_lt_aleph0 (Y i)).trans M.unc).le
      fun _ => fine_grid _ _
  obtain ⟨P,p,l,r,t⟩ := h.choose u ((ready M).and tests)
  exact ⟨P,p,l,r,P.first_stage,t,fun i => r.two (v i) (t i)⟩

theorem two (h : Supply κ L) {Y : Type} [Finite Y] [Nonempty Y] :
    BooleanTwo (Stage κ) (B κ) Y := by
  intro v
  obtain ⟨_,_,_,_,_,_,t⟩ := h.shared (light_empty h.1.aleph0_lt.le)
    (mk_le_aleph0 (α := Unit) |>.trans h.1.aleph0_lt.le) (Y := fun _ => Y) (fun _ => v)
  exact t ()

end Supply
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
