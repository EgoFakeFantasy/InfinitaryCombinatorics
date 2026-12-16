import InfinitaryCombinatorics.PCF.SpectralRelayTail

/-!
# A new transfer table from a previous one

Remove the least permitted factor before reading the sections, then
lift the new partial table over that constant fibre.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y Z : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
  {d : Y → Cardinal.{u}} {μ ν θ δ : Cardinal.{u}} {G : X → Set I} {C : Y → Set X}
  {T : Set I} {Λ D : Set Cardinal.{u}}

private theorem relay_tail_table (h : SpectralRelay a b d C)
    (hr : ∀ i, (a i).IsRegular) (hd : δ.IsRegular)
    (hi : #I < δ) (hp : ∀ i, δ < a i)
    (hb : ∀ x, Possible a (b x)) (inj : Function.Injective b)
    (light : LightIncidence b C)
    (gen : ∀ x, Generates a (b x) (G x)) (tr : SpectralTransfer a b G)
    (ok : ∀ y, Possible a (d y)) (sep : RankBound {ν | Possible a ν}) :
    ∃ A : Y → Set I, (∀ y, Generates a (d y) (A y)) ∧ SpectralTransfer a d A := by
  classical
  have prog (i) := hi.trans (hp i)
  rcases isEmpty_or_nonempty I with empty | non
  · choose A g using fun y => progressive_generator hr prog (ok y)
    refine ⟨A,g,?_⟩
    intro U p η ν hu
    exact (hu.isProper (U.subset_small U.empty_small fun i _ => isEmptyElim i)).elim
  obtain ⟨k,_,hk,_⟩ := progressive_enumeration hr prog
  choose t ht using fun x : {ν // Possible a ν} => (hk _).mp x.property
  let D := range t
  let l (z : D) := k z.val
  have il : Function.Injective l := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ e
    have eq : x = y := Subtype.ext ((ht x).symm.trans (e.trans (ht y)))
    exact Subtype.ext (congrArg t eq)
  have all (ν) (p : Possible a ν) : ν ∈ range l :=
    ⟨⟨t ⟨ν,p⟩,mem_range_self _⟩,ht _⟩
  have live (z : D) : Possible a (l z) := (hk _).mpr (mem_range_self _)
  apply h.tests hr hd hi hp hb inj _ light gen tr ok _ il live all
  all_goals
    intro θ ht
    obtain ⟨ρ,lo,cap⟩ := sep θ ht
    first | exact ⟨ρ,lo,fun x => cap _ (hb x)⟩ | exact ⟨ρ,lo,fun z => cap _ (live z)⟩

/-- No progressivity restriction on the old or new lists. -/
theorem SpectralRelay.transfer (h : SpectralRelay a b d C)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i) (hi : ℵ₀ ≤ #I)
    (inj : Function.Injective b) (light : LightIncidence b C)
    (gen : ∀ x, Generates a (b x) (G x)) (tr : SpectralTransfer a b G)
    (ok : ∀ y, Possible a (d y)) (sep : RankBound {ν | Possible a ν}) :
    ∃ A : Y → Set I, (∀ y, Generates a (d y) (A y)) ∧ SpectralTransfer a d A := by
  let δ := Order.succ #I
  let S := {i | δ < a i}
  let c (i : S) := a i.val
  let O := {x | Possible c (b x)}
  let N := {y | Possible c (d y)}
  have hs (i : S) := (mk_set_le S).trans_lt (hp i)
  have inc : LightIncidence (fun x : O => b x.val)
      (fun y : N => Subtype.val ⁻¹' C y.val) := by
    intro x
    exact (mk_le_of_injective
      (f := fun y : {y : N // x.val ∈ C y.val} =>
        (⟨y.val.val,y.property⟩ : {y // x.val ∈ C y}))
      (fun _ _ h => by
        have e := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext e))).trans_lt (light x.val)
  apply lift_spectral_tail (S := S) hr hp ok (fun i t =>
    (le_of_not_gt t).antisymm (Order.succ_le_of_lt (hp i)))
  apply relay_tail_table (a := c) (h.pull_rows hr S hs) (fun i => hr _) (isRegular_succ hi)
    ((mk_set_le S).trans_lt (Order.lt_succ _)) (fun i => i.property)
    (fun x : O => x.property) (inj.comp Subtype.val_injective) inc
    (fun x : O => (gen x.val).comap Subtype.val hr hs)
    (tr.pull_rows hr hp Subtype.val hs Subtype.val fun x => x.property)
    (fun y : N => y.property)
  exact sep.mono fun _ p => possible_of_possible hr (fun i => (mk_set_le S).trans_lt (hp i))
    (fun i : S => possible_coordinate a hr i.val) p

end InfinitaryCombinatorics.PCF
