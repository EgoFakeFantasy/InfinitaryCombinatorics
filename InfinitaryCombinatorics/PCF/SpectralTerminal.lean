import InfinitaryCombinatorics.PCF.SpectralRemoteScale

/-!
# Terminal witnesses inside arbitrary remote supports

Cut the spectrum inside the prescribed support, not on the original
product. The resulting singular threshold can be greater than the
global minimum for the given label.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- All lower ranks are strictly below one singular limit, and
arbitrarily large below this limit. -/
def TerminalTrace (a : I → Cardinal.{u}) (S : Set I) (μ ν : Cardinal.{u}) : Prop :=
  μ.IsSingular ∧ μ < ν ∧ OnSupport a S ν ∧ (∀ i ∈ S, a i ≠ ν) ∧
    (∀ θ, OnSupport a S θ → θ ≠ ν → θ < μ) ∧
    ∀ θ < μ, ∃ ρ, θ < ρ ∧ ρ < μ ∧ OnSupport a S ρ

theorem TerminalTrace.remote (h : TerminalTrace a S μ ν) : RemoteCut a μ ν :=
  ⟨h.2.1,S,h.2.2.1,h.2.2.2.1,fun _ p n => (h.2.2.2.2.1 _ p n).le⟩

theorem TerminalTrace.level_le (h : TerminalTrace a S μ ν)
    (r : RemoteLevel a δ ν) : δ ≤ μ :=
  le_of_not_gt fun t => r.2 _ t h.remote

/-- Every occurrence away from the entire coordinate fibre has a
terminal restriction for the same label. -/
theorem OnSupport.terminal (h : OnSupport a S ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ}) (none : ∀ i ∈ S, a i ≠ ν) :
    ∃ T ⊆ S, ∃ μ, TerminalTrace a T μ ν := by
  let c (i : S) := a i.val
  have hs (i : S) := (mk_set_le S).trans_lt (hp i.val)
  have reg (i : S) : (c i).IsRegular := hr _
  have ok : Possible c ν := (possible_restrict_iff hr S).mpr h
  have sp : RankBound {θ | Possible c θ} := by
    intro θ rt
    obtain ⟨ρ,l,cap⟩ := sep θ rt
    exact ⟨ρ,l,fun _ p => cap _ (possible_of_progressive hr hp
      (fun i : S => possible_coordinate a hr i.val) hs p)⟩
  have rem : RemoteRank c ν := by
    obtain ⟨_,U,hu,ht⟩ := ok
    exact ⟨univ,⟨U,hu,hu.1,ht⟩,fun i _ => none _ i.property⟩
  obtain ⟨μ,r⟩ := rem.level reg hs ok sp
  have sing := r.singular reg hs sp
  obtain ⟨lt,V,v,n,bound⟩ := r.1
  have cv (θ) : OnSupport a (Subtype.val '' V) θ ↔ OnSupport c V θ :=
    onSupport_image_local Subtype.val hr V (fun i _ => (mk_set_le _).trans_lt (hs i))
  have cap (θ) (p : OnSupport c V θ) (ne : θ ≠ ν) : θ < μ :=
    (bound _ p ne).lt_of_ne fun e => sing.not_isRegular
      (e ▸ ((possible_restrict_iff reg V).mpr p).1)
  have sub : Subtype.val '' V ⊆ S := by rintro _ ⟨i,_,rfl⟩; exact i.property
  refine ⟨_,sub,μ,sing,lt,(cv _).mpr v,fun i t => none _ (sub t),
    fun θ q => cap θ ((cv _).mp q),?_⟩
  intro θ low
  obtain ⟨ρ,l,u,p⟩ := r.between reg hs v n low
  exact ⟨ρ,l,cap _ p u.ne,(cv _).mpr p⟩

end InfinitaryCombinatorics.PCF
