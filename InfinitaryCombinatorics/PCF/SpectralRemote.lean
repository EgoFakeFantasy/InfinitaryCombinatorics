import InfinitaryCombinatorics.PCF.SpectralRouteSchedule

/-!
# Isolating a rank on a remote support

A label may appear both as a coordinate and away from its entire
coordinate fibre. Only the second occurrence demands a route.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- A witness avoiding all coordinates of its own value. -/
def RemoteRank (a : I → Cardinal.{u}) (ν : Cardinal.{u}) : Prop :=
  ∃ S, OnSupport a S ν ∧ ∀ i ∈ S, a i ≠ ν

/-- A remote witness with only one label above the threshold. -/
def RemoteCut (a : I → Cardinal.{u}) (μ ν : Cardinal.{u}) : Prop :=
  μ < ν ∧ ∃ S, OnSupport a S ν ∧ (∀ i ∈ S, a i ≠ ν) ∧
    ∀ θ, OnSupport a S θ → θ ≠ ν → θ ≤ μ

/-- The least isolation threshold, taken over all remote supports. -/
def RemoteLevel (a : I → Cardinal.{u}) (μ ν : Cardinal.{u}) : Prop :=
  RemoteCut a μ ν ∧ ∀ θ < μ, ¬ RemoteCut a θ ν

theorem RemoteCut.atom (h : RemoteCut a μ ν) :
    SpectralAtom a (Ioi μ) ν := by
  obtain ⟨lt,S,vis,_,cap⟩ := h
  exact ⟨lt,S,vis,fun θ hi p => by_contra fun ne =>
    (show μ < θ from hi).not_ge (cap _ p ne)⟩

theorem remoteCut_of_bound
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (ok : Possible a ν) (lt : μ < ν)
    (low : ∀ θ, OnSupport a S θ → θ < ν → θ ≤ μ)
    (vis : OnSupport a S ν) (none : ∀ i ∈ S, a i ≠ ν) :
    RemoteCut a μ ν := by
  obtain ⟨T,ht⟩ := progressive_generator hr hp ok
  have reach := (vis.split T).resolve_right fun p =>
    ht.not_on_compl hr hp (p.mono fun _ t => t.2)
  refine ⟨lt,_,reach,fun i p => none i p.1,fun θ hit ne => ?_⟩
  exact low _ (hit.mono inter_subset_left)
    ((Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp ht.small _
      (hit.mono inter_subset_right))).lt_of_ne ne)

/-- The global rank bound is used here only at the given label. -/
theorem RemoteRank.level (h : RemoteRank a ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (ok : Possible a ν) (sep : RankBound {θ | Possible a θ}) :
    ∃ μ, RemoteLevel a μ ν := by
  obtain ⟨μ,lt,cap⟩ := sep ν ok.1
  obtain ⟨S,vis,none⟩ := h
  have c : RemoteCut a μ ν := by
    refine remoteCut_of_bound hr hp ok lt ?_ vis none
    intro θ hit
    have reg := ((possible_restrict_iff hr S).mpr hit).1
    obtain ⟨U,hu,_,ht⟩ := hit
    exact cap _ ⟨reg,U,hu,ht⟩
  obtain ⟨ρ,cut,minimal⟩ := Cardinal.lt_wf.has_min {ρ | RemoteCut a ρ ν} ⟨μ,c⟩
  exact ⟨ρ,cut,fun θ l t => minimal θ t l⟩

end InfinitaryCombinatorics.PCF
