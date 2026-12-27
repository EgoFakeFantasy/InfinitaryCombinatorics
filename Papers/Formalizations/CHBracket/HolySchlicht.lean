import Formalizations.CHBracket.HostPairing

/-!
# The filter hypothesis for ω₁-Ramseyness

Holy and Schlicht, *A hierarchy of Ramsey-like cardinals*, Theorem
5.5(b), specialized to ω₁. We record closure under ω-sequences and
the indexed-family part of weak amenability. Both are enough here.
Goodness of the filter is in fact automatic in this case.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

/-- A common host for all subset parameters at each chosen height. -/
def AtHosts (κ : Cardinal.{0}) (P : ∀ {V : World}, Part V → Prop) : Prop :=
  ℵ₀ < κ ∧ ∀ ρ : Cardinal.{0}, ∃ θ > ρ, θ.IsRegular ∧ ∃ V : World, HLevel θ V ∧
    ∀ A : Z, A ⊆ K κ → ∃ M : Part V, M.X.card = κ ∧ M.Indexed κ ∧
      A ∈ M.X ∧ M.closed ∧ P M

def OmegaOneRamseyFilter (κ : Cardinal.{0}) : Prop :=
  AtHosts κ fun M => ∃ d : NormalFamily M.X κ, d.Good

theorem good_iff : OmegaOneRamseyFilter κ ↔
    AtHosts κ (fun M => Nonempty (NormalFamily M.X κ)) := by
  constructor
  · intro h
    refine ⟨h.1,fun ρ => ?_⟩
    obtain ⟨θ,t,r,V,l,g⟩ := h.2 ρ
    refine ⟨θ,t,r,V,l,fun A a => ?_⟩
    obtain ⟨M,b,s,p,c,d,_⟩ := g A a
    exact ⟨M,b,s,p,c,⟨d⟩⟩
  intro h
  refine ⟨h.1,fun ρ => ?_⟩
  obtain ⟨θ,t,r,V,l,g⟩ := h.2 ρ
  refine ⟨θ,t,r,V,l,fun A a => ?_⟩
  obtain ⟨M,b,s,p,c,⟨d⟩⟩ := g A a
  exact ⟨M,b,s,p,c,d,d.good s h.1 c⟩

theorem AtHosts.measures {P : ∀ {V : World}, Part V → Prop} (h : AtHosts κ P)
    (m : ∀ {V : World} (M : Part V), M.Indexed κ → P M → Nonempty (ModelMeasure M.W κ)) :
    SubsetMeasures κ := by
  refine ⟨h.1,fun A a => ?_⟩
  obtain ⟨θ,t,_,V,l,g⟩ := h.2 κ
  obtain ⟨M,_,s,p,c,d⟩ := g A a
  exact ⟨V,l.sequences h.1 t,M,s,p,c,m M s d⟩

namespace OmegaOneRamseyFilter
variable (h : OmegaOneRamseyFilter κ)
include h

theorem measures : SubsetMeasures κ :=
  (good_iff.mp h).measures fun _ s d => d.map fun f => f.measure s h.1

theorem inaccessible : κ.IsInaccessible := h.measures.inaccessible

theorem hasHulls : HasHulls κ := h.measures.hasHulls

end OmegaOneRamseyFilter

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
