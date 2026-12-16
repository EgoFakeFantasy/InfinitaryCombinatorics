import InfinitaryCombinatorics.PCF.SlopeIdeal

/-!
# All old-law graphs in either wedge read the prescribed value
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν χ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {r : Point δ → ℕ → Point δ × ℕ} {D : ℕ → ℕ}

variable {g : Point δ → ℕ}

theorem slopeIdeal.station_graph (hi : Function.Injective e)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le U)
    (hs : HeightDiverges U g)
    (hg : U.Eventually fun j => D (g j) ≤ Function.invFun e j) :
    (slopeIdeal e (fastStations e a) D).Le (heightLaw U (fastHeights a) g) := by
  intro T ht
  obtain ⟨b,hb⟩ := (slopeIdeal.small hi).mp ht
  have hj : U.Eventually fun j => e (Function.invFun e j) = j :=
    he _ ((Ideal.finiteSet ℕ).eventually_of_forall fun x =>
      congrArg e (Function.leftInverse_invFun hi x))
  have hn : U.Eventually fun j => ¬ T (fastHeights a j (g j)) := by
    apply U.eventually_mono (U.eventually_and hj (U.eventually_and (hs b) hg))
    rintro j ⟨hj,hb',hh⟩
    have h := hb (g j) hb'.le (Function.invFun e j) hh
    simpa only [fastStations,Function.leftInverse_invFun hi (g j),hj,fastHeights] using h
  exact U.subset_small hn fun _ hx hh => hh hx

theorem slopeIdeal.read {ρ : Cardinal.{u}} (h : CutRowData k μ G C)
    (hu : U.IsUltrafilterDual)
    (hl : (slopeIdeal e r D).Le (heightLaw U (fastHeights a) g))
    (ht : HasTrueCofinality (frame (rowArray k) (slopeIdeal e r D)) (length ρ)) :
    HasTrueCofinality (frame (fun j => finStep (k j) (a+g j+1)) U) (length ρ) := by
  apply (raw_height_iff h.aleph h.size hu (fun j => a+g j) ρ).mp
  exact slope_extension (rowArray_regular h.aleph)
    (heightSlab.proper (Ideal.finiteSet_isProper.pushforward _))
    (hu.isProper.pushforward _) hl ht

/-- Neither graph restriction thins the original station law. -/
theorem SeparatedSlopes.graphs (hp : SeparatedSlopes k e a τ ν)
    (h : CutRowData k μ G C) (hi : Function.Injective e) :
    ∃ D : ℕ → ℕ, StrictMono D ∧ (∀ x, x < D x) ∧
      ∀ U : Ideal (Point δ), U.IsUltrafilterDual →
        ((Ideal.finiteSet ℕ).pushforward e).Le U → ∀ g : Point δ → ℕ,
        ((U.Eventually fun j => D (Function.invFun e j) ≤ g j) →
          HasTrueCofinality (frame (fun j => finStep (k j) (a+g j+1)) U) (length τ)) ∧
        (HeightDiverges U g → (U.Eventually fun j => D (g j) ≤ Function.invFun e j) →
          HasTrueCofinality (frame (fun j => finStep (k j) (a+g j+1)) U) (length ν)) := by
  obtain ⟨F,hF,hx,hf,hs⟩ := hp
  refine ⟨F,hF,hx,fun W hw he g => ⟨fun hg => ?_,fun hd hg => ?_⟩⟩
  · exact slopeIdeal.read h hw (heightSlab.graph he hg) hf
  exact slopeIdeal.read h hw (slopeIdeal.station_graph hi he hd hg) hs

end InfinitaryCombinatorics.PCF
