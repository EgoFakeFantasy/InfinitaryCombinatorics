import InfinitaryCombinatorics.PCF.CutSiteCylinder

/-!
# Positive and large tests for two exact prescribed marginals
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
/-- Both directions are needed for proper laws. The first tests all
positive source sets. The second tests all co-large source sets. -/
structure MarginalGate (R : Set (Point δ) → Set (Point δ))
    (J V : Ideal (Point δ)) : Prop where
  reflects : ∀ T : Set (Point δ), J.Small (R T) → V.Small T
  carries : ∀ T : Set (Point δ), V.Eventually T → J.Eventually (R T)

theorem MarginalGate.source (g : MarginalGate (clubSites P) J V)
    (w : ClubPressure E P) :
    ((siteCylinder P J).fubini CutFiber.law).Le V :=
  fun T hh => g.reflects T ((siteCylinder.shadow w J T).mp hh)

theorem MarginalGate.site (g : MarginalGate (clubSites P) J V) :
    (sumDemand (siteCylinder P J) CutFiber.law V).pushforward CutFiber.site = J := by
  refine Ideal.ext fun A => ⟨?_,?_⟩
  · rintro ⟨T,hT,hh⟩
    refine J.subset_small (J.union_small hh (g.carries T hT)) ?_
    intro i hi
    by_cases hl : i ∈ clubSites P T
    · obtain ⟨U,hU,he⟩ := hl
      exact Or.inl ⟨U,hU,hi,he⟩
    exact Or.inr hl
  exact fun ha => sumDemand.above _ _ _ _ (siteCylinder.above P J _ ha)

theorem MarginalGate.necessary (w : ClubPressure E P)
    (h₁ : K.pushforward CutFiber.site = J) (h₂ : K.fubini CutFiber.law = V) :
    MarginalGate (clubSites P) J V := by
  constructor
  · intro T ht
    rw [← h₂]
    exact fubini_above (siteCylinder.minimal (K := K) (J := J)
      (by rw [h₁]; exact fun _ hh => hh)) CutFiber.law _ ((siteCylinder.shadow w J T).mpr ht)
  intro T ht
  rw [← h₁]
  rw [← h₂] at ht
  exact K.eventually_mono ((Ideal.fubini_eventually_iff _ _ _).mp ht)
    fun x hx => ⟨x.law,x.valid,hx⟩

end InfinitaryCombinatorics.PCF
