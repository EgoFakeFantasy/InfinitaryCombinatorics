import InfinitaryCombinatorics.PCF.SpectralRouteHistory

/-!
# Routes on subproducts

Restriction keeps precisely the vertices still possible on the
subproduct; no new vertex or edge has to be added.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

/-- Both alternatives in a route are local to the tested support. -/
theorem SpectralRoute.pull (h : SpectralRoute a b (fun y x => x ∈ C y))
    (hr : ∀ i, (a i).IsRegular) (S : Set I) (hp : ∀ i : S, #S < a i.val) :
    let c (i : S) := a i.val
    let Y := {x | Possible c (b x)}
    SpectralRoute c (fun y : Y => b y.val)
      (fun y x => x.val ∈ C y.val) := by
  intro c Y y T ht
  have ex := (onSupport_image_local Subtype.val hr T
    (fun i _ => (mk_set_le _).trans_lt (hp i))).mpr ht
  obtain ⟨_,⟨i,hi,rfl⟩,e⟩ | ⟨x,hx,lt,obs⟩ := h _ _ ex
  · exact Or.inl ⟨i,hi,e⟩
  have lo := (onSupport_image_local Subtype.val hr T
    (fun i _ => (mk_set_le _).trans_lt (hp i))).mp obs
  exact Or.inr ⟨⟨x,(possible_restrict_iff hr S).mpr (obs.mono
    (by rintro _ ⟨i,_,rfl⟩; exact i.property))⟩,hx,lt,lo⟩

/-- Remove the bottom coordinate fibre when a strict intermediate
regular cardinal is needed for the history. -/
theorem SpectralRoute.table (h : SpectralRoute a b (fun y x => x ∈ C y))
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (ok : ∀ x, Possible a (b x)) (all : ∀ ν, Possible a ν → ν ∈ range b)
    (inj : Function.Injective b) (sep : SeparatedRanks b) (light : LightIncidence b C) :
    ∃ G : X → Set I, (∀ x, Generates a (b x) (G x)) ∧ SpectralTransfer a b G := by
  let δ := Order.succ #I
  let S := {i | δ < a i}
  let c (i : S) := a i.val
  let Y := {x | Possible c (b x)}
  have hs (i : S) := (mk_set_le S).trans_lt (hp i)
  have inc : LightIncidence (fun x : Y => b x.val)
      (fun y : Y => Subtype.val ⁻¹' C y.val) := by
    intro x
    exact (mk_le_of_injective
      (f := fun y : {y : Y // x.val ∈ C y.val} =>
        (⟨y.val.val,y.property⟩ : {y // x.val ∈ C y}))
      (fun _ _ q => by
        have e := congrArg Subtype.val q
        exact Subtype.ext (Subtype.ext e))).trans_lt (light x.val)
  have full (ν) (p : Possible c ν) : ν ∈ range (fun x : Y => b x.val) := by
    obtain ⟨x,rfl⟩ := all _ (possible_of_progressive hr hp
      (fun i : S => possible_coordinate a hr i.val) hs p)
    exact ⟨⟨x,p⟩,rfl⟩
  obtain ⟨R,rr,paid⟩ := (h.pull hr S hs).control
    (C := fun y : Y => Subtype.val ⁻¹' C y.val) (fun i => hr _) (isRegular_succ hi)
    ((mk_set_le S).trans_lt (Order.lt_succ _)) (fun i => i.property)
    (fun x : Y => x.property) full (inj.comp Subtype.val_injective)
    (fun θ ht => by
      obtain ⟨ρ,lt,cap⟩ := sep θ ht
      exact ⟨ρ,lt,fun x => cap x.val⟩) inc
  exact lift_spectral_tail (S := S) hr hp ok
    (fun i t => (le_of_not_gt t).antisymm (Order.succ_le_of_lt (hp i)))
    ⟨_,paid.table rr (fun i => hr i.val) hs (fun x => x.property)⟩

end InfinitaryCombinatorics.PCF
