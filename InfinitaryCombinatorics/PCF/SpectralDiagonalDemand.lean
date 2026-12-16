import InfinitaryCombinatorics.PCF.SpectralDiagonalExit

/-!
# The least charged terminal occurrence

Minimality is taken only among the supports on which the diagonal
exit fails, not among the remote supports in general.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- An occurrence whose endpoint cannot be handled by the local rule. -/
def DiagonalDemand (a : I → Cardinal.{u}) (μ ν : Cardinal.{u}) : Prop :=
  ∃ S, TerminalTrace a S μ ν ∧ ¬ DiagonalExit a S ν

/-- The first level that needs a paid edge. -/
def DemandLevel (a : I → Cardinal.{u}) (μ ν : Cardinal.{u}) : Prop :=
  DiagonalDemand a μ ν ∧ ∀ θ < μ, ¬ DiagonalDemand a θ ν

theorem DiagonalDemand.terminal (h : DiagonalDemand a μ ν) : TerminalRank a μ ν :=
  ⟨_,h.choose_spec.1⟩

theorem DiagonalDemand.short (h : DiagonalDemand a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) :
    μ.ord.cof ≤ #I := by
  obtain ⟨S,t,bad⟩ := h
  exact le_of_not_gt fun e => bad (t.exit hr hp ((mk_set_le _).trans_lt e))

theorem diagonalDemand_of_no_exit
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ}) (vis : OnSupport a S ν)
    (no : ∀ i ∈ S, a i ≠ ν) (bad : ¬ DiagonalExit a S ν) :
    ∃ μ, DiagonalDemand a μ ν := by
  obtain ⟨U,sub,μ,t⟩ := vis.terminal hr hp sep no
  exact ⟨μ,U,t,fun v => bad (v.mono sub)⟩

/-- Every unpaid occurrence still carries a rank above any cut
strictly below the assigned level. -/
theorem DemandLevel.between (h : DemandLevel a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ}) (vis : OnSupport a S ν)
    (no : ∀ i ∈ S, a i ≠ ν) (bad : ¬ DiagonalExit a S ν)
    (lt : θ < μ) : ∃ ρ, θ < ρ ∧ ρ < ν ∧ OnSupport a S ρ := by
  obtain ⟨U,sub,δ,t⟩ := vis.terminal hr hp sep no
  have up : μ ≤ δ := le_of_not_gt fun v => h.2 _ v ⟨U,t,fun q => bad (q.mono sub)⟩
  obtain ⟨ρ,l,u,p⟩ := t.2.2.2.2.2 θ (lt.trans_le up)
  exact ⟨ρ,l,u.trans t.2.1,p.mono sub⟩

end InfinitaryCombinatorics.PCF
