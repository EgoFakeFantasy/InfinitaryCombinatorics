import InfinitaryCombinatorics.PCF.SquareTailCover

/-!
# Press down a genuine cutoff, then fix a finite menu on one stationary subset
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

theorem ContinuousCut.squareMenu (hw : ContinuousCut w i) (hr : κ.IsRegular)
    (hh : ℵ₀ < κ) (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k)
    (hc : ContinuousBelow k) (hG : JechSystem (squareSample k) G)
    (hs : ReflectsAt {j ∈ StrictLimitPoints C | ¬ SquareTall k C j} i) :
    ∃ T : Set (Point κ), PcfProject.Stationary T ∧ ∃ a < i, ∃ N : ℕ, ∀ x ∈ T,
      ∀ j ∈ C, a < j → j < w x → ∃ n < N, (j,0) ∈ G (squareCode (k (w x)) n) := by
  classical
  letI := point_nonempty hr
  letI := Cardinal.noMaxOrder hr.aleph0_le
  have hco : Order.cof (Point κ) = κ := (Ordinal.cof_toType _).trans hr.cof_ord
  have hcf := hco.trans_ne hh.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point κ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hh : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} κ)
  have hT := stationary_inter_isClub hcf (hw.reflected hr hs)
    (strictLimitPoints_isClub hcf (show IsCofinal (univ : Set (Point κ)) from
      fun x => ⟨x,mem_univ x,le_rfl⟩))
  have hex (x) (hx : w x ∈ {j ∈ StrictLimitPoints C | ¬ SquareTall k C j} ∧
      x ∈ StrictLimitPoints (univ : Set (Point κ))) :
      ∃ y < x, ∃ N : ℕ, ∀ j ∈ C, w y < j → j < w x →
        ∃ n < N, (j,0) ∈ G (squareCode (k (w x)) n) := by
    obtain ⟨a,ha,N,hN⟩ := squareTailCover hu hk hg hc hG hx.1.1 hx.1.2
    have hlt : ∃ y < x, a < w y := by
      by_contra! hn
      apply ha.not_ge
      apply hw.normal.mem_lowerBounds_upperBounds_of_isSuccLimit
        (isSuccLimit_of_mem_strictLimitPoints_univ hx.2)
      rintro _ ⟨z,hz,rfl⟩
      exact hn z hz
    obtain ⟨y,hy,hy'⟩ := hlt
    exact ⟨y,hy,N,fun j hj hz => hN j hj (hy'.trans hz)⟩
  choose! f hf hf' using hex
  choose! g hg' using hf'
  obtain ⟨a,S,hs',hstat,ha⟩ := exists_stationary_subset_eqOn_const_of_small_initial_segments
    hcf (smallInitialSegments_ord_toType_of_isRegular hr) hT (f := f) hf
  obtain ⟨N,R,hR,hR',he⟩ := exists_stationary_eqOn_const_of_small_codomain hcf hω g hstat
  refine ⟨R,hR',w a,hw.lt _,N,fun x hx => ?_⟩
  rw [← show f x = a from ha (hR hx),← show g x = N from he hx]
  exact hg' x (hs' (hR hx))

end InfinitaryCombinatorics.PCF
