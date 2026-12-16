import InfinitaryCombinatorics.PCF.GapMeshReadings

/-!
# Thick rectangles over arbitrary stationary source sets in Sh:805, Theorem 2.7
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {A T C S : Set (Point δ)} {U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}}
  {Y : Type u} {K : Ideal Y} {r : Y → ℕ}
  {M N : Set ℕ} {d m : ℕ} {W : Ideal (Point δ × ℕ)}

/-- A new mesh can be chosen after the additional countable screen.
The lower bound is sharp throughout the square; at the first possible
terminal value the whole stripe ideal itself has the stated scale. -/
def GapMeshTransfer (k : Point δ → Cardinal.{u}) (i t : Point δ)
    (a : ℕ) (e : ℕ → Point δ) (τ : Cardinal.{u}) : Prop :=
  ∀ l : ℕ → Cardinal.{u}, ∃ M N, ThickAxis M ∧ ThickAxis N ∧
    (∀ W : Ideal (Point δ × ℕ), W.IsUltrafilterDual → (gapRectangle e a M N).Le W →
      ∀ ν, HasTrueCofinality (frame (rowArray k) W) (length ν) →
      ν ≤ τ ∧ (omegaStep (k t) < ν ∨ omegaSquareStep (k i) < ν ∧ ν ∉ range l)) ∧
    (τ = horizontalRow k 0 t →
      (∀ ν : Cardinal.{u}, ν.IsRegular → omegaSquareStep (k i) < ν →
        ν < omegaStep (k t) → ν ∈ range l) →
      HasTrueCofinality (frame (rowArray k) (gapRectangle e a M N)) (length τ))

theorem FirstGapLadder.thick_transfer (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hs : TracePlateau k μ G S d) :
    GapMeshTransfer k i t a e (c 0) := by
  intro l
  obtain ⟨M,N,z⟩ := p.mesh h hs l
  refine ⟨M,N,z.stations,z.heights,fun _ hU he _ ht => z.bounds p h hU he ht,?_⟩
  intro ht hl
  have hr := rowArray_regular h.aleph
  apply tcf_of_all_extensions hr (rowArray_progressive h.aleph h.size)
    (gapRectangle.proper _ _ z.stations z.heights)
  intro W hW he
  obtain ⟨ν,hv,hν⟩ := ultra_tcf_indexed hr hW
  obtain ⟨hu,hd⟩ := z.bounds p h hW he hν
  have heq : ν = c 0 := by
    apply hu.eq_of_not_lt
    intro hlt
    have hs' : ν ≤ omegaStep (k t) := Order.lt_succ_iff.mp (hlt.trans_eq ht)
    have hl' := hs'.lt_of_ne (fun h' =>
      (omegaStep_singular (h.aleph t)).not_isRegular (h' ▸ hv))
    exact hd.elim (fun hn => hn.not_ge hs') (fun hh => hh.2 (hl _ hv hh.1 hl'))
  exact heq ▸ hν

theorem FiniteRowClub.stationary_thick_transfer (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c, horizontalRow k 0 t < μ ∧ FirstGapLadder k μ S i t a e c ∧
          GapMeshTransfer k i t a e (c 0)} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨T,ht,d,hs⟩ := hf.trace_plateau hd hu hk hg hc hw h.system hS
  obtain ⟨a,ha⟩ := hf.stationary_first_gap hm hd hu hk hb hg hc he hw hbad hs.stationary
  refine ⟨a,PcfProject.stationary_mono ?_ ha⟩
  rintro i ⟨hi,hi',hik,hcf,t,e,c,hl,p⟩
  refine ⟨strictLimitPoints_mono ht hi,hi',hik,hcf,t,e,c,hl,?_,p.thick_transfer h hs⟩
  exact ⟨p.toStrictBlockLadder.monotone ht,p.later,p.first,p.address,p.lower,p.large⟩

end InfinitaryCombinatorics.PCF
