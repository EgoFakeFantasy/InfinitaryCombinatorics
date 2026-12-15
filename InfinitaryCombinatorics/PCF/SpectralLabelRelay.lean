import InfinitaryCombinatorics.PCF.SpectralRelayReserve

/-!
# Upgrading arbitrary subsets of the spectrum

A computational form of the criterion needs no second family of
actual generators. Only a relay on the labels has to be supplied.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y Z : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ D : Set Cardinal.{u}}

/-- One-step propagation of a rank reserve, stated without enumerations. -/
theorem LabelRelay.reserve (r : LabelRelay a D Λ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (old : SpectralReserve a D) (src : ∀ ν ∈ D, Possible a ν)
    (dst : ∀ ν ∈ Λ, Possible a ν) : SpectralReserve a Λ := by
  letI : Infinite I := aleph0_le_mk_iff.mp hi
  obtain ⟨X,b,inj,rfl⟩ := possible_list hr hp src
  obtain ⟨Y,d,j,rfl⟩ := possible_list hr hp dst
  obtain ⟨E,hit,cap⟩ := r
  let C (y : Y) := {x | E (b x) (d y)}
  have h : SpectralRelay a b d C := by
    intro y S hs
    obtain ⟨_,⟨x,rfl⟩,hx,ok⟩ := hit (d y) (mem_range_self _) S hs
    exact ⟨x,hx,ok⟩
  apply old.relay hr hp hi inj (fun y => dst _ (mem_range_self y)) h
  intro x
  let f (y : {y // x ∈ C y}) : {ν // ν ∈ range d ∧ E (b x) ν} :=
    ⟨d y.val,mem_range_self _,y.property⟩
  apply (lift_lt.{u,u+1}).mp
  apply lt_of_le_of_lt _ (cap _ (mem_range_self x))
  rw [← lift_id'.{u,u+1} #{ν // ν ∈ range d ∧ E (b x) ν},lift_mk_le']
  exact ⟨f,fun u v e => Subtype.ext (j (congrArg Subtype.val e))⟩

end InfinitaryCombinatorics.PCF
