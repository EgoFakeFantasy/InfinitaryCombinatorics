import InfinitaryCombinatorics.PCF.SquareCompanion

/-!
# Applying the same-cut alternative within an arbitrary original club
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

theorem FiniteRowClub.square_local_failure (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hC : IsClub C)
    (hpure : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hlo : ¬ PcfProject.Stationary {i | SquareTall k C i}) :
    PcfProject.Stationary {i | Order.cof (Iio i) = ℵ₀ ∧ ¬ SquareTall k C i ∧
      ∃ τ, SquareCompanion k μ C i τ} := by
  obtain ⟨D,hDC,hD,B,hB,hr⟩ := hf.terrace_reflection hm hd hu hk hb hg hc hw hC
  have h : CutRowData k μ B C := ⟨hm,hu,hk,hb,hg,hc,hw,hpure,hB⟩
  obtain ⟨E,hED,_,_,hs⟩ := hf.countable_square_alternative hm hd hu hk hb hg hc he hw hbad hD
  rcases hs with hs|hs
  · exact False.elim (hlo (stationary_mono (fun _ h' =>
      SquareTall.monotone h'.1 (hED.trans hDC)) hs))
  obtain ⟨A,hA,ha⟩ := (not_stationary_iff_exists_club_avoids _).mp hlo
  apply PcfProject.stationary_mono _ (stationary_inter_isClub
    (cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu) hs hA)
  rintro i ⟨⟨hi,_,U,hU,τ,ht⟩,hia⟩
  have hV := hU.enlarge hED
  have hiD := strictLimitPoints_subset_of_dirSupClosed hD.dirSupClosed hV.strict_limit
  exact ⟨hi,ha i hia,τ,hr.square_companion h hDC hi hiD (ha i hia) hV ht⟩

end InfinitaryCombinatorics.PCF
