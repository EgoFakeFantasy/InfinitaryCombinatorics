import InfinitaryCombinatorics.PCF.ClubLawMaximum

/-!
# A closed family of genuine cut laws surviving every global club
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def clubWindow (P : Point δ → Set (Ideal (Point δ))) (D : Set (Point δ)) (i : Point δ) :
    Set (Ideal (Point δ)) := {U ∈ P i | U.Eventually D}

def clubSites (P : Point δ → Set (Ideal (Point δ))) (D : Set (Point δ)) : Set (Point δ) :=
  {i | (clubWindow P D i).Nonempty}

structure ClubPressure (E : Set (Point δ)) (P : Point δ → Set (Ideal (Point δ))) :
    Prop where
  cut : ∀ i U, U ∈ P i → CutLaw E i U
  closed : ∀ i U, LawCluster (P i) U → U ∈ P i
  many : ∀ D, IsClub D → PcfProject.Stationary (clubSites P D)

theorem clubWindow_mono (h : T ⊆ D) : clubWindow P T i ⊆ clubWindow P D i :=
  fun U hw => ⟨hw.1,U.eventually_mono hw.2 fun _ hh => h hh⟩

theorem ClubPressure.window (v : ClubPressure E P) (hc : LawCluster (clubWindow P D i) U) :
    U ∈ clubWindow P D i :=
  ⟨v.closed _ _ (hc.enlarge fun _ h => h.1),hc.retain fun _ h => h.2⟩

theorem ClubPressure.top (v : ClubPressure E P) (h : ClubReading b) (hi : i ∈ clubSites P D) :
    ∃ τ, IsGreatest (ClubScores b (clubWindow P D i)) τ :=
  h.greatest hi (fun _ h' => (v.cut _ _ h'.1).ultra) (fun _ hc => v.window hc)

end InfinitaryCombinatorics.PCF
