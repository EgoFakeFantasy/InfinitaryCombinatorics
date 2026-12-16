import InfinitaryCombinatorics.PCF.HeightLawCases

/-!
# A precise large-gap obstruction to decoding every height law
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

def DecodedHeights (k : Point δ → Cardinal.{u}) (t : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) : Prop :=
  ∀ L : Ideal (ULift.{u} ℕ), FreeHeights L → ∀ ν,
    HasTrueCofinality (frame (fun n : ULift.{u} ℕ => c (n.down+1)) L) (length ν) →
      L.Eventually fun n => LandsAt k t a c ν n.down

def OuterReentry (k : Point δ → Cardinal.{u}) (t : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) : Prop :=
  ∃ L : Ideal (ULift.{u} ℕ), FreeHeights L ∧ ∃ ν, σ ≤ ν ∧ ν ≤ c 0 ∧
    HasTrueCofinality (frame (fun n : ULift.{u} ℕ => c (n.down+1)) L) (length ν) ∧
      ∃ q, ReentryLaw k t q a c ν L

theorem RowThreshold.decodes (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j) :
    DecodedHeights k t a c ∨ OuterReentry k t a c σ ∨
      (μ < c 0 ∧ IsCofinal {n | μ < c (n+1)}) := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  unfold DecodedHeights at hn
  push Not at hn
  obtain ⟨D,hD,ν,ht,hb⟩ := hn
  have hv : ν ∈ lateValues c := ⟨D,hD,ht⟩
  have hν := z.upper _ hv
  rcases (p.law_cases h hd he hD ht).resolve_left hb with hq|⟨hi,hh⟩
  · exact Or.inl ⟨D,hD,ν,z.least.2 hv,hν,ht,hq⟩
  refine Or.inr ⟨hi.trans_le hν,fun b => ?_⟩
  by_contra hb'
  exact hD.ultra.1.not_eventually_false (D.eventually_mono
    (D.eventually_and (hD.tail b) hh) fun n hh' => hb' ⟨n.down,hh'.2.1,hh'.1⟩)

theorem RowThreshold.decode_square (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j)
    (hb : c 0 ≤ omegaSquareStep (k t)) : DecodedHeights k t a c := by
  rcases z.decodes p h hd he with hg|⟨_,_,_,_,hu,_,_,hq⟩|⟨hx,_⟩
  · exact hg
  · exact (hq.accumulation.smaller.not_ge (hu.trans (hb.trans hq.jump))).elim
  have hδ := (cof_ord_of_cardinal_sequence h.strict h.below he).trans
    ((Ordinal.cof_toType _).trans hd.cof_ord)
  obtain ⟨m,hm⟩ := squareCode_of_regular (h.aleph t) (p.toStationRowLadder.regular_over h 0).1
    ((base_lt_horizontalRow k 0 t).trans_le p.large) hb
  exact (hx.not_ge ((hm.trans_lt (squareCode_below (h.aleph t) (h.below t) h.singular
    (h.uncountable.trans_eq hδ.symm) m)).le)).elim

end InfinitaryCombinatorics.PCF
