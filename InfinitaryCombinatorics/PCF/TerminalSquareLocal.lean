import InfinitaryCombinatorics.PCF.ReflectedSquareFinite

/-!
# Actual high terminal readings preclude reflection of all low cuts on the same trace
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

/-- No tower, uniqueness or marked-branch assumption. A single
true high value at the upper cut is enough. -/
theorem SquareTall.local_club (h : SquareTall k C i)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k) (hi : ℵ₀ < Order.cof (Iio i)) :
    ∃ D : Set (Iio i), IsClub D ∧ ∀ j ∈ D, j.val ∈ StrictLimitPoints C → SquareTall k C j.val := by
  classical
  suffices hn : ¬ ReflectsAt {j ∈ StrictLimitPoints C | ¬ SquareTall k C j} i by
    obtain ⟨D,hD,hd⟩ := (not_stationary_iff_exists_club_avoids _).mp hn
    exact ⟨D,hD,fun j hj hl => Classical.byContradiction fun hx => hd j hj ⟨hl,hx⟩⟩
  intro hs
  obtain ⟨τ,hgt,U,hU,ht⟩ := h
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hU.strict_limit)
  have h₀ (j) := (hu.trans (hk j)).le
  have hp (j) := (mk_ord_toType δ).trans_lt (hk j)
  obtain ⟨G,hG⟩ := jech_9_5 (squareSample_regular h₀) (squareSample_progressive h₀ hp)
  obtain ⟨hr,w,hw⟩ := normal_path_to_cut (κ := Order.cof (Iio i)) (i := i) rfl hi
  obtain ⟨T,hT,a,ha,N,hN⟩ := hw.squareMenu hr hi hu hk hg hc hG hs
  obtain ⟨R,hR,hR',hpick⟩ := hw.squareFinite hr hi rfl hu hk hg hc hG hl hT N
  choose! v hv hv' using hpick
  let P (n : ℕ) (j : Point δ) := (j,0) ∈ G (v n)
  have hcover : U.Eventually (finitePredicateUnion P (Finset.range N)) := by
    apply U.eventually_mono (U.eventually_and hU.sites (hU.finalSeg a ha))
    rintro j ⟨⟨hj,hji⟩,haj⟩
    obtain ⟨y,hy⟩ := hw.cofinal j hji
    obtain ⟨x,hx,hle⟩ := stationary_isCofinal hR' y
    obtain ⟨n,hn,ht'⟩ := hN x (hR hx) j hj haj (hy.trans_le (hw.normal.strictMono.monotone hle))
    exact ⟨n,Finset.mem_range.mpr hn,hv' n hn x hx ht'⟩
  obtain ⟨n,hn,he⟩ := hU.ultra.exists_eventually_of_finset_cover (P := P) _ hcover
  let z (j : Point δ) := (j,0)
  have hp' (x) : #(Point δ) < squareSample k x := by
    rcases x with ⟨j,_|n⟩
    · exact (hp j).trans (base_lt_horizontalRow k 0 j)
    exact (hp j).trans (squareCode_span _ n).1
  have hle : τ ≤ v n := hG.tcf_le_of_mem (hU.ultra.pushforward z)
    ((readout_tcf_iff z (squareSample_regular h₀) hp' hU.ultra τ).mpr ht) he
  exact hgt.not_ge (hle.trans (hv n (Finset.mem_range.mp hn)))

end InfinitaryCombinatorics.PCF
