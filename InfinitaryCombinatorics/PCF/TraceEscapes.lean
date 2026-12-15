import InfinitaryCombinatorics.PCF.TraceTransfer

/-!
# Escapes measured on a fixed stationary source

The tail law is required to live on the given sites below the cut,
not merely on some surrounding club. All heights in the resulting
sequence jump past the first ω-block at their own finite level.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d : ℕ}

/-- At every site of this stationary set of cuts the finite-row
escapes occur at arbitrarily large heights on the same trace E. -/
theorem TracePlateau.stationary_escapes (h : TracePlateau k μ B E d)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hn : ¬ OmegaOneClub k μ) :
    PcfProject.Stationary {i ∈ StrictLimitPoints E | ∀ n : ℕ, ∃ m ≥ n, RowEscape k E i m} := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hcf : Order.cof (Point δ) ≠ ℵ₀ :=
    ((Ordinal.cof_toType _).trans hd.cof_ord).trans_ne hu.ne'
  intro T hT
  by_contra hx
  apply hn
  have hc' := strictLimitPoints_isClub hcf (stationary_isCofinal h.stationary)
  refine h.transfer hm hd hu hk hb hg hc he hw hB (hc'.inter hcf hT) ?_
  intro i hi
  have hl := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ E) hi.1)
  have hs := hc.singular hg hl hu (hk i)
  have hμ : omegaStep (k i) < μ := by
    obtain ⟨t,hit⟩ := exists_gt i
    obtain ⟨j,hj,htj⟩ := stationary_isCofinal h.stationary t
    exact (omegaStep_le (hg (hit.trans_le htj)) (h.singular j hj)).trans_lt (hb j)
  by_contra hh
  apply hx
  refine ⟨i,⟨hi.1,fun n => ?_⟩,hi.2⟩
  by_contra he'
  apply hh
  refine ⟨n,fun m hm' => ?_⟩
  exact (rowPacket_iff_no_escape (fun j => (hu.trans (hk j)).le)
    (fun j => (mk_ord_toType δ).trans_lt (hk j)) hg hc hB hl hs hm hμ (h.rows m)).mpr
      (fun hesc => he' ⟨m,hm',hesc⟩)

/-- Common site trace and cut, variable ultrafilter and variable
height. The ordinal label bound escapes to the second block. -/
def EscapingLaws (k : Point δ → Cardinal.{u}) (E : Set (Point δ))
    (i : Point δ) (d : ℕ) (A : ℕ → Ideal (Point δ)) : Prop :=
  ∀ n, CutLaw E i (A n) ∧ ∃ m ≥ max d n, ∃ ν, finStep (omegaStep (k i)) (m+1) ≤ ν ∧
    HasTrueCofinality (frame (pairedRow k (fun _ => m)) (A n)) (length ν)

theorem escapingLaws_of_escapes (h : ∀ n : ℕ, ∃ m ≥ n, RowEscape k E i m)
    (d : ℕ) : ∃ A, EscapingLaws k E i d A := by
  choose m hm hesc using fun n => h (max d n)
  have aux (n) : ∃ U : Ideal (Point δ), CutLaw E i U ∧ ∃ ν,
      finStep (omegaStep (k i)) (m n+1) ≤ ν ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => m n)) U) (length ν) := by
    obtain ⟨ν,⟨_,U,hu,hs,hf,ht⟩,hl⟩ := hesc n
    exact ⟨U,⟨hu,hs,hf⟩,ν,hl,ht⟩
  choose A ha ht using aux
  exact ⟨A,fun n => ⟨ha n,m n,hm n,ht n⟩⟩

end InfinitaryCombinatorics.PCF
