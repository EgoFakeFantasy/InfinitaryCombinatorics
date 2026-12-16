import InfinitaryCombinatorics.PCF.StationCylinder

/-!
# Splitting by owner after adding a completely free height coordinate
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {E : Set I} {D : I → Ideal X}
  {L : Ideal X} {P : Ideal (X × ℕ)} {π : X → I}
  {a : X → Cardinal.{u}} {δ τ : Cardinal.{u}}

theorem SplitLaw.cylinder (w : SplitLaw J D E π) :
    SplitLaw J (fun i => stationCylinder (D i)) E (fun p => π p.1) := by
  refine ⟨w.proper,w.large,fun i hi => stationCylinder_proper (w.inner i hi),?_⟩
  intro i hi
  exact (D i).subset_small (w.cells i hi) fun _ hh => hh.choose_spec

theorem split_cylinder_le (hl : (J.fubini D).Le (P.pushforward Prod.fst)) :
    (J.fubini (fun i => stationCylinder (D i))).Le P :=
  stationCylinder_le.mpr hl

theorem stationCylinder_push {U : Ideal (X × ℕ)} (hu : (stationCylinder L).Le U) :
    L.Le (U.pushforward Prod.fst) := stationCylinder_le.mp hu

end InfinitaryCombinatorics.PCF
