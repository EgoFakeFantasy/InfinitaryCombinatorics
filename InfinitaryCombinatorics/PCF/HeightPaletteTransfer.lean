import InfinitaryCombinatorics.PCF.PaletteCrossings

/-!
# Sh:805, Theorem 2.7: all height laws on the entire axis, with no thinning
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

def HeightDichotomy (k : Point δ → Cardinal.{u}) (t : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) : Prop :=
  HeightPalette k t a c ∧
    (PersistentLanding k t a c σ univ ∨ HeightCrossings c σ) ∧
    ∀ ν ∈ lateValues c, ∀ τ ∈ lateValues c, ν < τ → HeightCrossings c ν

theorem DecodedHeights.dichotomy (d : DecodedHeights k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (z : RowThreshold k t c σ) : HeightDichotomy k t a c σ := by
  have w := d.palette p h
  exact ⟨w,w.least_or_cross p h z,fun _ hv _ hw => w.crossings p h hv hw⟩

theorem FiniteRowClub.stationary_palette (hf : FiniteRowClub k μ)
    (hm : μ.IsSingular) (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hk : ∀ i, δ < k i) (hb : ∀ i, k i < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k)
    (he : ∀ ξ < μ, ∃ i, ξ < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hbad : ¬ OmegaOneClub k μ) (hS : PcfProject.Stationary S) :
    ∃ a, PcfProject.Stationary {i ∈ StrictLimitPoints S | Order.cof (Iio i) = ℵ₀ ∧
      (k i).IsSingular ∧ (k i).ord.cof = ℵ₀ ∧
        ∃ t e c σ, FirstGapLadder k μ S i t a e c ∧ RowThreshold k t c σ ∧
          (HeightDichotomy k t a c σ ∨ OuterReentry k t a c σ ∨
            (μ < c 0 ∧ IsCofinal {n | μ < c (n+1)})) ∧
          (c 0 ≤ omegaSquareStep (k t) → HeightDichotomy k t a c σ) ∧
          ∀ U : Ideal (Point δ), U.IsUltrafilterDual → ((Ideal.finiteSet ℕ).pushforward e).Le U →
            ThresholdResponse k i U σ (c 0)} := by
  letI := Cardinal.noMaxOrder hd.aleph0_le
  letI := point_nonempty hd
  obtain ⟨C,_,_,_,_,_,_,H⟩ := hf.receiver_data hm hd hu hk hb hg hc hw IsClub.univ
  have h := H.cutRowData hm hu hk hb hg hc hw
  obtain ⟨a,ha⟩ := hf.stationary_threshold hm hd hu hk hb hg hc he hw hbad hS
  refine ⟨a,PcfProject.stationary_mono ?_ ha⟩
  rintro i ⟨hi,hi',hik,hcf,t,e,c,σ,_,p,_,_,_,z,_,_,_,hr⟩
  exact ⟨hi,hi',hik,hcf,t,e,c,σ,p,z,
    (z.decodes p h hd he).imp_left fun d => d.dichotomy p h z,
    fun hx => (z.decode_square p h hd he hx).dichotomy p h z,hr⟩

end InfinitaryCombinatorics.PCF
