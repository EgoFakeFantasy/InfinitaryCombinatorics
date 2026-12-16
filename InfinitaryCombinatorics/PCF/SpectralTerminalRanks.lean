import InfinitaryCombinatorics.PCF.SpectralTerminalCover
import InfinitaryCombinatorics.PCF.SpectralRemoteFrontier

/-!
# Width of the ranks of all terminal occurrences

Unlike a remote level of the original product, the limit here
is local to just one restriction. The same rank may participate
at different limits.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- The value occurs at the indicated terminal limit, with no
minimality condition across the other supports. -/
def TerminalRank (a : I → Cardinal.{u}) (μ ν : Cardinal.{u}) : Prop :=
  ∃ S, TerminalTrace a S μ ν

theorem TerminalRank.possible (h : TerminalRank a μ ν)
    (hr : ∀ i, (a i).IsRegular) : Possible a ν :=
  h.choose_spec.remote.atom.possible hr

theorem TerminalRank.limit (h : TerminalRank a μ ν)
    (hr : ∀ i, (a i).IsRegular) (lt : θ < μ) :
    ∃ ρ, Possible a ρ ∧ θ < ρ ∧ ρ < μ := by
  obtain ⟨S,t⟩ := h
  obtain ⟨ρ,l,u,hit⟩ := t.2.2.2.2.2 _ lt
  have reg := ((possible_restrict_iff hr S).mpr hit).1
  obtain ⟨U,hu,_,hc⟩ := hit
  exact ⟨ρ,⟨reg,U,hu,hc⟩,l,u⟩

/-- Every original generator retains a tail of the lower spectrum. -/
theorem TerminalRank.hit (h : TerminalRank a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (lt : θ < μ) (gen : Generates a ν T) :
    ∃ ρ, θ < ρ ∧ ρ < μ ∧ OnSupport a T ρ := by
  obtain ⟨S,t⟩ := h
  obtain ⟨V,⟨sub,gv⟩,us⟩ := gen.unsplit_subset hr hp
  have hit := (t.2.2.1.split V).resolve_right fun p =>
    gv.not_on_compl hr hp (p.mono fun _ e => e.2)
  obtain ⟨γ,l,pay⟩ := t.residual hr hp us (hit.mono inter_subset_right)
  obtain ⟨ρ,ll,u,q⟩ := t.2.2.2.2.2 _ (max_lt lt l)
  exact ⟨ρ,(le_max_left _ _).trans_lt ll,u,
    (pay _ q ((le_max_right _ _).trans_lt ll)).mono sub⟩

/-- Pull the original label into any progressive list covering
the available interval. Rows outside the spectrum are harmless. -/
theorem TerminalRank.window (h : TerminalRank a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (lt : θ < μ)
    (reg : ∀ x, (b x).IsRegular) (prog : ∀ x, #X < b x)
    (all : ∀ ρ, Possible a ρ → θ < ρ → ρ < μ → ρ ∈ range b) :
    Possible b ν := by
  let D := {x | Possible a (b x)}
  let c (x : D) := b x.val
  have sm : SmallOn c #I univ ν := by
    apply (smallOn_iff_meets_generators hr hp hi (fun x : D => x.property)
      (h.possible hr) univ).mpr
    intro T ht
    obtain ⟨ρ,l,u,hit⟩ := h.hit hr hp lt ht
    have rr := ((possible_restrict_iff hr T).mpr hit).1
    obtain ⟨U,hu,pos,hc⟩ := hit
    have ok : Possible a ρ := ⟨rr,U,hu,hc⟩
    obtain ⟨x,rfl⟩ := all _ ok l u
    exact ⟨⟨x,ok⟩,mem_univ _,U,hu,pos,hc⟩
  obtain ⟨U,hu,_,hc⟩ := sm.onSupport
  exact possible_of_possible reg (fun x => (mk_set_le D).trans_lt (prog x))
    (fun x : D => possible_coordinate b reg x.val) ⟨(h.possible hr).1,U,hu,hc⟩

end InfinitaryCombinatorics.PCF
