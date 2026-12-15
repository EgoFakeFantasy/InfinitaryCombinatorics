import InfinitaryCombinatorics.PCF.PeakGridSeparation

/-!
# A single-height crossing against any grid upper station is bounded
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
/-- The upper station can vary with the tested point. Closing once
under a choice of upper stations pushes all crossings back to the
same lower generator at a stationary grid point. -/
theorem PeakGeneratorGrid.no_cofinal_cross (h : PeakGeneratorGrid k μ G H p)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ j, δ < k j) (hb : ∀ j, k j < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hr : ∀ ν < μ, OnSupport (pairedRow k (fun _ => m)) C ν →
      ν ∈ range (pairedRow k (fun _ => m)))
    (hn : p n < m) :
    ¬ IsCofinal {j ∈ C | ∃ l ∈ H, (j,m+1) ∈ G (finStep (k l) (p n+1))} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  let X := {j ∈ C | ∃ l ∈ H, (j,m+1) ∈ G (finStep (k l) (p n+1))}
  intro hx
  choose! a ha he using fun j (hj : j ∈ X) => hj.2
  obtain ⟨F,hF,hf⟩ := club_closed_below hd hu a
  have hcf := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
  have hs := stationary_inter_isClub hcf h.stationary
    (hF.inter hcf (strictLimitPoints_isClub hcf hx))
  obtain ⟨i,hi,_⟩ := stationary_isCofinal hs (Classical.choice (point_nonempty hd))
  apply higher_row_not_covered (X := X) hm hu hk hb hg hc h.system hn hr
    (fun _ hj => hj.1) hi.2.2
  intro j hj hji
  exact h.system.transitive _ (a j,p n+1)
    (h.nested _ hi.1 _ (ha j hj) (hf i hi.2.1 j hji) n) (he j hj)

end InfinitaryCombinatorics.PCF
