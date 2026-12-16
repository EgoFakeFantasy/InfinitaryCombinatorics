import InfinitaryCombinatorics.PCF.TrueStationLaw
import InfinitaryCombinatorics.PCF.PrescribedPpCuts

/-!
# A fixed enumeration of all regular labels through the square block
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν κ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j t : Point δ} {A C E S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {n m : ℕ}
  {w : Point κ → Point δ} {T : Set (Point κ)} {L : Cardinal.{u}}

/-- No regular above the base and at most its ω² step is left out. -/
noncomputable def squareCode (L : Cardinal.{u}) (n : ℕ) : Cardinal.{u} :=
  finStep (omegaStep^[n.unpair.1] L) (n.unpair.2+1)

theorem squareCode_regular (h : ℵ₀ ≤ L) (n : ℕ) : (squareCode L n).IsRegular :=
  finStep_regular (h.trans (le_iterate_omegaStep _ _)) _

theorem squareCode_span (L : Cardinal.{u}) (n : ℕ) :
    L < squareCode L n ∧ squareCode L n ≤ omegaSquareStep L := by
  refine ⟨(le_iterate_omegaStep L _).trans_lt (lt_finStep_succ _ _),?_⟩
  have hh : omegaStep^[n.unpair.1+1] L ≤ omegaSquareStep L :=
    le_ciSup (f := fun m : ℕ => omegaStep^[m] L) Cardinal.bddAbove_of_small _
  rw [Function.iterate_succ_apply'] at hh
  exact (finStep_lt_omegaStep _ _).le.trans hh

theorem squareCode_of_regular (h : ℵ₀ ≤ L) (hr : τ.IsRegular)
    (hl : L < τ) (hu : τ ≤ omegaSquareStep L) : ∃ n : ℕ, τ = squareCode L n := by
  obtain ⟨m,hm⟩ := regular_below_square hr (h.trans_lt hl) hu
  clear hu
  induction m with
  | zero => exact (hl.not_ge hm).elim
  | succ m ih =>
    rcases le_or_gt τ (omegaStep^[m] L) with hb|hb
    · exact ih hb
    rw [Function.iterate_succ_apply'] at hm
    have hlt := hm.lt_of_ne (fun he => (omegaStep_singular
      (h.trans (le_iterate_omegaStep L m))).2 (he ▸ hr).cof_ord)
    obtain ⟨n,hn⟩ := below_omegaStep hlt
    obtain ⟨r,he⟩ := mem_finStep_interval hb hn.le
    exact ⟨Nat.pair m r.val,by simpa only [squareCode,Nat.unpair_pair] using he⟩

theorem squareCode_below (h : ℵ₀ ≤ L) (hl : L < μ) (hs : μ.IsSingular)
    (hu : ℵ₀ < μ.ord.cof) (n : ℕ) : squareCode L n < μ := by
  have hx (m : ℕ) : omegaStep^[m] L < μ := by
    induction m with
    | zero => exact hl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      apply (omegaStep_le ih hs).lt_of_ne
      intro he
      have hc := omegaStep_cof_eq (h.trans (le_iterate_omegaStep L m))
      rw [he] at hc
      exact hu.ne' hc
  exact finStep_lt (hx _) hs _

end InfinitaryCombinatorics.PCF
