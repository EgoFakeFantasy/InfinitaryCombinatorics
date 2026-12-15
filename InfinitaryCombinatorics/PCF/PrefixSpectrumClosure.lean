import InfinitaryCombinatorics.PCF.UpperTowerLaws

/-!
# A club-sized omitted spectrum or a stationary terminal realization
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
/-- The first option is an interleaved sequence on a club all of whose
bounded spectra miss the original terminal range. In the other option
the original addresses are either fixed on a stationary set or sit
strictly in its gaps. In particular the shifted image is not confused
with a stationary set of original sites. -/
theorem RecurrentPrefixTower.address_alternative (h : RecurrentPrefixTower k μ G E Q T V b)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j)
    (hp : ∀ j, #(Point δ) < k j)
    (hG : JechSystem (rowArray k) G) (hq : Q ⊆ E)
    (hg : StrictMono k) (hc : ContinuousBelow k) (he : ∀ ξ < μ, ∃ i, ξ < k i) :
    (∃ A ⊆ T, IsClub A ∧ (∀ i ∈ A, omegaSquareStep (k i) < b i) ∧
      ∀ τ < μ, OnSupport b A τ → τ ∉ range (horizontalRow k 0)) ∨
    ∃ S g, PcfProject.Stationary S ∧ TowerAddresses k b T S g ∧
      (g = id ∨ ((∀ j ∈ S, j < g j) ∧ Disjoint (g '' S) T)) := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  let L := {j ∈ StrictLimitPoints T | b j ∈ range (horizontalRow k 0)}
  by_cases hL : PcfProject.Stationary L
  · right
    obtain ⟨g,hg'⟩ := h.addresses hu hk hg hc (S := L) (fun _ hj => hj.1) (fun _ hj => hj.2)
    let R := {j ∈ L | j = g j}
    let H := {j ∈ L | j < g j}
    have heither : PcfProject.Stationary (R ∪ H) := by
      refine stationary_mono ?_ hL
      intro j hj
      rcases (hg'.lower _ hj).eq_or_lt with h'|h'
      · exact Or.inl ⟨hj,h'⟩
      exact Or.inr ⟨hj,h'⟩
    rcases (stationary_union_iff hcf).mp heither with hr|hh
    · refine ⟨R,id,hr,⟨fun _ hj => hg'.sub hj.1,?_,fun _ _ => le_rfl,fun _ _ _ _ h => h⟩,
        Or.inl rfl⟩
      intro j hj
      exact (congrArg (horizontalRow k 0) hj.2).trans (hg'.value _ hj.1)
    have hp' := hg'.restrict (show H ⊆ L from fun _ hj => hj.1)
    exact ⟨H,g,hh,hp',Or.inr ⟨fun _ hj => hj.2,hp'.off_club fun _ hj => hj.2⟩⟩
  left
  obtain ⟨D,hD,havoid⟩ := (not_stationary_iff_exists_club_avoids L).mp hL
  let A := StrictLimitPoints T ∩ D
  have ha : IsClub A := (strictLimitPoints_isClub hcf h.club.isCofinal).inter hcf hD
  have hs : A ⊆ T := inter_subset_left.trans
    (strictLimitPoints_subset_of_dirSupClosed h.club.dirSupClosed)
  have hbad (i) (hi : i ∈ A) : b i ∉ range (horizontalRow k 0) :=
    fun h' => havoid i hi.2 ⟨hi.1,h'⟩
  refine ⟨A,hs,ha,fun i hi => h.sharp i (hs hi) (hbad _ hi),?_⟩
  intro τ ht hw
  obtain ⟨i,hi,rfl⟩ := (h.spectrum (fun j => hu.le.trans (hk j).le) hp hG hq
    hg.monotone he hs ht).mp hw
  exact hbad i (hi.elim id (fun hx => strictLimitPoints_subset_of_dirSupClosed ha.dirSupClosed hx))

end InfinitaryCombinatorics.PCF
