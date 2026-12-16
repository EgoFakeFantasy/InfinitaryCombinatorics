import InfinitaryCombinatorics.PCF.CutColorFailure

/-!
# The unbounded-threshold cut relation; thresholds belong to individual laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
def allLateCuts (k : Point δ → Cardinal.{u}) (i : Point δ) : Set (Ideal (Point δ)) :=
  {U | ∃ a, U ∈ HighContact k univ a i}

theorem allLateCuts.ultra (x : CutFiber (allLateCuts k)) : x.law.IsUltrafilterDual := by
  obtain ⟨a,u,_⟩ := x.valid
  exact u.ultra

def lateFront (k : Point δ → Cardinal.{u}) := clubSites (allLateCuts k)

theorem lateFront.mem_iff : i ∈ lateFront k E ↔ ∃ U a, U ∈ HighContact k E a i := by
  refine ⟨?_,?_⟩
  · rintro ⟨U,⟨a,w,ht⟩,he⟩
    exact ⟨U,a,⟨w.ultra,U.eventually_mono (U.eventually_and w.sites he)
      (fun _ hj => ⟨hj.2,hj.1.2⟩),w.finalSeg⟩,ht⟩
  rintro ⟨U,a,w,ht⟩
  exact ⟨U,⟨a,w.enlarge (subset_univ _),ht⟩,U.eventually_mono w.sites fun _ hj => hj.1⟩

theorem lateFront.mono (hs : S ⊆ T) : lateFront k S ⊆ lateFront k T := by
  rintro i ⟨U,hU,ht⟩
  exact ⟨U,hU,U.eventually_mono ht fun _ hj => hs hj⟩

theorem ClubReservoir.late (w : ClubReservoir E (HighContact k E a)) :
    PcfProject.Stationary (lateFront k E) := by
  refine stationary_mono ?_ (w.many _ IsClub.univ)
  rintro i ⟨U,hU,_⟩
  exact lateFront.mem_iff.mpr ⟨U,a,hU⟩

end InfinitaryCombinatorics.PCF
