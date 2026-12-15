import InfinitaryCombinatorics.PCF.PlateauSubstitution

/-!
# One club testing the full increasing exhaustion

On that club a passing level must both capture all earlier
sites from its own level and allow an actual non-overshooting
tail law. If either fails, its fixed larger test level carries
a whole system of jumps.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d e : ℕ} {D : Set (Point δ)}
  {P : ℕ → Set (Point δ)} {r : ℕ → ℕ}

theorem terminal_le_of_mem (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (he : U.Eventually fun j => (j,0) ∈ B ν) : τ ≤ ν := by
  let z (j : Point δ) := (j,0)
  have hp' (x) : #(Point δ) < rowArray k x := by
    rcases x with ⟨j,_|n⟩
    · exact (hp j).trans ((lt_omegaStep _).trans (Order.lt_succ _))
    exact (hp j).trans (lt_finStep_succ _ n)
  exact hB.tcf_le_of_mem (hu.pushforward z)
    ((readout_tcf_iff z (rowArray_regular hk) hp' hu τ).mpr ht) he

theorem AboveTrace.not_captured (h : AboveTrace k E i)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hx : i ∈ StrictLimitPoints (E ∩ D))
    (hm : ∀ j ∈ E ∩ D, j < i → (j,0) ∈ B (Order.succ (omegaStep (k i)))) : False := by
  let X := (E ∩ D) ∩ Iio i
  have hx' : i ∈ StrictLimitPoints X := by
    refine ⟨hx.1,fun t ht => ?_⟩
    obtain ⟨j,hj,hjt,hji⟩ := hx.2 t ht
    exact ⟨j,⟨hj,hji⟩,hjt,hji⟩
  obtain ⟨V,hv,hl⟩ := exists_ultrafilterDual_ideal_extending _ (strict_cut_proper hx')
  obtain ⟨hcut,he⟩ := cutWindow.law (C := E) hv hl (fun _ hj => ⟨hj.1.1,hj.2⟩)
  obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) hv
  exact (h V hcut ν ht).not_ge (terminal_le_of_mem hk hp hB hv ht
    (V.eventually_mono he fun j hj => hm j hj.1 hj.2))

/-- The target level map is fixed before any of the receiving
cuts, the tail ultrafilters or their values are chosen. -/
def ReceiverTests (k : Point δ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (P : ℕ → Set (Point δ)) (r f : ℕ → ℕ)
    (D : Set (Point δ)) : Prop :=
  ∀ i ∈ D, ∀ d, ((∀ j ∈ P d ∩ D, j < i → (j,0) ∈ B (Order.succ (omegaStep (k i)))) ∧
    ¬ AboveTrace k (P d) i) ∨ TailJumpSystem k (P (f d)) i (r (f d))

theorem TraceTerrace.receiver_tests (h : TraceTerrace k μ B C P r)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hC : IsClub C) :
    ∃ D ⊆ C, IsClub D ∧ (∀ i ∈ D, Order.IsSuccLimit i) ∧
      ∃ f : ℕ → ℕ, (∀ d, d ≤ f d) ∧ ReceiverTests k B P r f D := by
  classical
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  have hco : Order.cof (Point δ) = δ := (Ordinal.cof_toType _).trans hd.cof_ord
  have hcf := hco.trans_ne hu.ne'
  have hω : Cardinal.lift.{u,0} (#ℕ) < Cardinal.lift.{0,u} (Order.cof (Point δ)) := by
    simpa only [mk_nat,lift_aleph0,hco] using
      (Cardinal.lift_lt.mpr hu : Cardinal.lift.{0,u} ℵ₀ < Cardinal.lift.{0,u} δ)
  choose f hf Z hZ htest using h.reflector hm hd hu hk hb hg hc hw hB
  let W := C ∩ ⋂ d, Z d
  have hW : IsClub W := hC.inter hcf (IsClub.iInter hcf hω hZ)
  have hx (d) := strictLimitPoints_isClub hcf
    (stationary_isCofinal (stationary_inter_isClub hcf (h.level d).stationary hW))
  let Y := W ∩ ⋂ d, StrictLimitPoints (P d ∩ W)
  have hlim (i) (hi : i ∈ Y) := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) (mem_iInter.mp hi.2 0))
  refine ⟨Y,fun _ hi => hi.1.1,hW.inter hcf (IsClub.iInter hcf hω hx),hlim,f,hf,?_⟩
  intro i hi d
  have hwz : W ⊆ Z d := fun _ hj => mem_iInter.mp hj.2 d
  rcases htest d i ⟨hi.1.1,hwz hi.1⟩ (hlim i hi) with hcov | hjump
  · refine Or.inl ⟨fun j hj => hcov j ⟨hj.1,hwz hj.2.1⟩,?_⟩
    exact fun hv => hv.not_captured (fun j => (hu.trans (hk j)).le)
      (fun j => (mk_ord_toType δ).trans_lt (hk j)) hB (mem_iInter.mp hi.2 d)
      (fun j hj => hcov j ⟨hj.1,hwz hj.2⟩)
  exact Or.inr hjump

end InfinitaryCombinatorics.PCF
