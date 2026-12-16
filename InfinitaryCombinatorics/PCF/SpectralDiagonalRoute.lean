import InfinitaryCombinatorics.PCF.SpectralDiagonalCover
import InfinitaryCombinatorics.PCF.SpectralFlexibleControl

/-!
# One simultaneous schedule for the remaining vertices

A label may have some occurrences handled by the local rule and
others needing edges. Only the latter constrain its cutoff.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- This is a count on the original product only. -/
theorem diagonal_route
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (sep : RankBound {θ | Possible a θ})
    (inj : Function.Injective b) (ok : ∀ x, Possible a (b x))
    (all : ∀ ν, Possible a ν → ν ∈ range b)
    (width : ∀ μ, #{ν // DemandLevel a μ ν} ≤ lift.{u+1} μ) :
    ∃ C : X → Set X, LightIncidence b C ∧ FlexibleRoute a b (fun y x => x ∈ C y) := by
  classical
  let Y := {y | ∃ μ, DiagonalDemand a μ (b y)}
  have pick (y : Y) : ∃ μ, DemandLevel a μ (b y.val) := by
    obtain ⟨μ,h,u⟩ := Cardinal.lt_wf.has_min {μ | DiagonalDemand a μ (b y.val)} y.property
    exact ⟨μ,h,fun θ l j => u _ j l⟩
  choose d level using pick
  have thin (μ) : #{y // d y = μ} ≤ μ := by
    apply (lift_le.{u+1,u}).mp
    apply le_trans _ (width μ)
    rw [← lift_id'.{u,u+1} #{ν // DemandLevel a μ ν},lift_mk_le']
    refine ⟨fun y => ⟨b y.val.val,?_⟩,?_⟩
    · exact Eq.mp (congrArg (fun ρ => DemandLevel a ρ (b y.val.val)) y.property) (level y.val)
    intro y z h
    exact Subtype.ext (Subtype.ext (inj (congrArg Subtype.val h)))
  have lim : RouteLimits b d := by
    refine fun y => ⟨aleph0_pos.trans_le (level y).1.terminal.choose_spec.1.aleph0_le,?_⟩
    intro θ lt
    obtain ⟨ρ,h,l,u⟩ := (level y).1.terminal.limit hr lt
    obtain ⟨x,rfl⟩ := all _ h
    exact ⟨x,l,u⟩
  have sp : SeparatedRanks b := by
    intro θ ht
    obtain ⟨ρ,lo,cap⟩ := sep θ ht
    exact ⟨ρ,lo,fun x => cap _ (ok x)⟩
  obtain ⟨p,low,cost⟩ := lim.through sp (fun x => (ok x).1) thin #(Section a)
  have cap (y : Y) : d y ≤ #(Section a) := (level y).1.terminal.choose_spec.2.1.le.trans (ok y.val).upper
  let C (y : X) := {x | ∃ h : y ∈ Y, p ⟨y,h⟩ < b x ∧ b x < b y}
  refine ⟨C,?_,?_⟩
  · intro x
    let D := {y | d y ≤ #(Section a) ∧ p y < b x}
    let f (y : {y // x ∈ C y}) : D :=
      ⟨⟨y.val,y.property.choose⟩,cap _,y.property.choose_spec.1⟩
    exact (mk_le_of_injective (f := f) fun _ _ e =>
      Subtype.ext (congrArg (fun t : D => t.val.val) e)).trans_lt (cost x)
  intro y S vis
  by_cases done : ∃ i ∈ S, a i = b y
  · exact Or.inl done
  push Not at done
  by_cases free : DiagonalExit a S (b y)
  · exact Or.inr (Or.inl free)
  have hy : y ∈ Y := diagonalDemand_of_no_exit hr hp sep vis done free
  let z : Y := ⟨y,hy⟩
  obtain ⟨ρ,l,u,hit⟩ := (level z).between hr hp sep vis done free (low z (cap z))
  have reg := ((possible_restrict_iff hr S).mpr hit).1
  obtain ⟨U,hu,pos,hc⟩ := hit
  obtain ⟨x,rfl⟩ := all ρ ⟨reg,U,hu,hc⟩
  exact Or.inr <| Or.inr ⟨x,⟨hy,l,u⟩,u,U,hu,pos,hc⟩

end InfinitaryCombinatorics.PCF
