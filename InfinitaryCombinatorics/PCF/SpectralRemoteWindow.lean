import InfinitaryCombinatorics.PCF.SpectralRemoteLimit

/-!
# Remote levels and interval products

A minimum at a singular threshold forces the rank into the product
of every available upper interval of lower ranks. There is no
requirement that the original factors themselves approach the cut.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- Every generator gets a lower, still visible rank in the window. -/
theorem RemoteLevel.hit (h : RemoteLevel a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hs : μ.IsSingular) (lt : θ < μ) (gen : Generates a ν T) :
    ∃ ρ, θ < ρ ∧ ρ < μ ∧ OnSupport a T ρ := by
  obtain ⟨_,S,vis,none,cap⟩ := h.1
  have part := (vis.split T).resolve_right fun p =>
    gen.not_on_compl hr hp (p.mono fun _ t => t.2)
  obtain ⟨ρ,l,u,r⟩ := h.between hr hp part (fun i t => none i t.1) lt
  have reg := ((possible_restrict_iff hr _).mpr r).1
  exact ⟨ρ,l,(cap _ (r.mono inter_subset_left) u.ne).lt_of_ne (fun e =>
    hs.not_isRegular (e ▸ reg)),r.mono inter_subset_right⟩

/-- Pull the original label into any progressive list covering
the available interval. Rows outside the spectrum are harmless. -/
theorem RemoteLevel.window (h : RemoteLevel a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (hs : μ.IsSingular) (lt : θ < μ)
    (reg : ∀ x, (b x).IsRegular) (prog : ∀ x, #X < b x)
    (all : ∀ ρ, Possible a ρ → θ < ρ → ρ < μ → ρ ∈ range b) :
    Possible b ν := by
  let D := {x | Possible a (b x)}
  let c (x : D) := b x.val
  have sm : SmallOn c #I univ ν := by
    apply (smallOn_iff_meets_generators hr hp hi (fun x : D => x.property)
      (h.possible hr) univ).mpr
    intro T ht
    obtain ⟨ρ,l,u,hit⟩ := h.hit hr hp hs lt ht
    have rr := ((possible_restrict_iff hr T).mpr hit).1
    obtain ⟨U,hu,pos,hc⟩ := hit
    have ok : Possible a ρ := ⟨rr,U,hu,hc⟩
    obtain ⟨x,rfl⟩ := all _ ok l u
    exact ⟨⟨x,ok⟩,mem_univ _,U,hu,pos,hc⟩
  obtain ⟨U,hu,_,hc⟩ := sm.onSupport
  exact possible_of_possible reg (fun x => (mk_set_le D).trans_lt (prog x))
    (fun x : D => possible_coordinate b reg x.val) ⟨(h.possible hr).1,U,hu,hc⟩

end InfinitaryCombinatorics.PCF
