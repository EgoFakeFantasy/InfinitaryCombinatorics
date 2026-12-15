import InfinitaryCombinatorics.PCF.TowerLegalSites

/-!
# Order closure and the pullback of the actual terminal law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
theorem TowerAddresses.restrict (p : TowerAddresses k b T S g) (hs : A ⊆ S) :
    TowerAddresses k b T A g :=
  ⟨hs.trans p.sub,fun _ hj => p.value _ (hs hj),fun _ hj => p.lower _ (hs hj),
    fun _ hj => p.upper _ (hs hj)⟩

theorem TowerAddresses.inverse (p : TowerAddresses k b T S g) :
    ∃ w : Point δ → Point δ, ∀ j ∈ S, w (g j) = j := by
  have hx (j) : ∃ t, ∀ l ∈ S, g l = j → t = l := by
    by_cases hj : j ∈ g '' S
    · obtain ⟨t,ht,rfl⟩ := hj
      exact ⟨t,fun _ hl heq => p.strict.injOn ht hl heq.symm⟩
    exact ⟨j,fun _ hl heq => (hj ⟨_,hl,heq⟩).elim⟩
  choose w hw using hx
  exact ⟨w,fun j hj => hw _ j hj rfl⟩

/-- Moving a point into its gap does not move any accumulation cut,
even after an arbitrary further restriction of the domain. -/
theorem TowerAddresses.limits (p : TowerAddresses k b T S g) (hT : IsClub T) :
    StrictLimitPoints (g '' S) = StrictLimitPoints S := by
  ext i
  constructor
  · intro hi
    refine ⟨hi.1,fun t ht => ?_⟩
    obtain ⟨_,⟨r,hr,rfl⟩,htr,hri⟩ := hi.2 _ ht
    obtain ⟨_,⟨s,hs,rfl⟩,hrs,hsi⟩ := hi.2 _ hri
    have hlt : r < s := lt_of_not_ge fun hsr =>
      hrs.not_ge (p.strict.monotoneOn hs hr hsr)
    exact ⟨s,hs,htr.trans (p.upper r hr s (p.sub hs) hlt),(p.lower s hs).trans_lt hsi⟩
  intro hi
  have hi' := strictLimitPoints_subset_of_dirSupClosed hT.dirSupClosed
    (strictLimitPoints_mono p.sub hi)
  refine ⟨hi.1,fun t ht => ?_⟩
  obtain ⟨j,hj,htj,hji⟩ := hi.2 _ ht
  exact ⟨g j,⟨j,hj,rfl⟩,htj.trans_le (p.lower j hj),p.upper j hj i hi' hji⟩

theorem TowerAddresses.pull (p : TowerAddresses k b T S g)
    {w : Point δ → Point δ} (hw : ∀ j ∈ S, w (g j) = j)
    (hU : CutLaw (g '' S) i U) :
    CutLaw S i (U.pushforward w) := by
  refine ⟨hU.ultra.pushforward _,?_,?_⟩
  · apply (Ideal.pushforward_eventually_iff _ _ _).mpr
    apply U.eventually_mono hU.sites
    rintro _ ⟨⟨j,hj,rfl⟩,hji⟩
    rw [hw _ hj]
    exact ⟨hj,(p.lower j hj).trans_lt hji⟩
  intro t ht
  obtain ⟨_,⟨r,hr,rfl⟩,htr,hri⟩ := hU.strict_limit.2 t ht
  apply (Ideal.pushforward_eventually_iff _ _ _).mpr
  apply U.eventually_mono (U.eventually_and hU.sites (hU.finalSeg _ hri))
  rintro _ ⟨⟨⟨s,hs,rfl⟩,_⟩,hrs⟩
  rw [hw _ hs]
  have hlt : r < s := lt_of_not_ge fun hsr =>
    hrs.not_ge (p.strict.monotoneOn hs hr hsr)
  exact htr.trans (p.upper r hr s (p.sub hs) hlt)

end InfinitaryCombinatorics.PCF
