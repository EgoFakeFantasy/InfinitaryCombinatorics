import InfinitaryCombinatorics.PCF.MixedLowCuts

/-!
# The weakest guard on a joint law fixing its station projection
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {E : Set I} {D : I → Ideal X}
  {L : Ideal X} {P : Ideal (X × ℕ)} {π : X → I}
  {a : X → Cardinal.{u}} {δ τ : Cardinal.{u}}

/-- A small family of stations may be discarded with all their slots.
No smallness in the height direction is imposed. -/
def stationCylinder (L : Ideal X) : Ideal (X × ℕ) where
  Small A := L.Small fun l => ∃ r, A (l,r)
  empty_small := L.subset_small L.empty_small fun _ h => h.choose_spec
  subset_small h f := L.subset_small h fun _ hh => ⟨_,f _ hh.choose_spec⟩
  union_small h h' := by
    apply L.subset_small (L.union_small h h')
    rintro l ⟨r,hr|hr⟩
    · exact Or.inl ⟨r,hr⟩
    exact Or.inr ⟨r,hr⟩

theorem stationCylinder_le :
    (stationCylinder L).Le P ↔ L.Le (P.pushforward Prod.fst) := by
  constructor
  · intro h A hA
    apply h
    exact L.subset_small hA fun _ hh => hh.choose_spec
  intro h A hA
  exact P.subset_small (h _ hA) fun p hp => ⟨p.2,hp⟩

theorem stationCylinder_project (L : Ideal X) :
    (stationCylinder L).pushforward Prod.fst = L := by
  apply Ideal.ext
  intro A
  exact ⟨fun h => L.subset_small h fun _ hx => ⟨0,hx⟩,
    fun h => L.subset_small h fun _ hx => hx.choose_spec⟩

theorem stationCylinder_proper (h : L.IsProper) : (stationCylinder L).IsProper :=
  fun hh => h (L.subset_small hh fun _ _ => ⟨0,trivial⟩)

end InfinitaryCombinatorics.PCF
