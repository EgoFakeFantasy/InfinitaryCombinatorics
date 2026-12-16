import InfinitaryCombinatorics.PCF.FiniteHeightPalette

/-!
# Exact monochromatic height scales, not just upper bounds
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

theorem DecodedHeights.scale (d : DecodedHeights k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hz : IsCofinal Z) (hZ : ∀ n ∈ Z, LandsAt k t a c ν n) :
    SpectralTrace (fun n : ULift.{u} ℕ => c (n.down+1)) (heightFr Z) ν ν := by
  refine heightTrace_of_unique (p.late_regular h) (p.late_width h) hz ?_
  rintro ξ ⟨D,hd,he,ht⟩
  have hf := freeHeights_of_extends hd he
  have hin : D.Eventually fun n => n.down ∈ Z := he _ ⟨0,fun _ _ hy hn => hn hy⟩
  by_contra hn
  exact hd.1.not_eventually_false (D.eventually_mono (D.eventually_and (d D hf ξ ht) hin)
    fun n hh => hn (hh.1.unique (hZ n.down hh.2) h.strict))

theorem DecodedHeights.mem_iff (d : DecodedHeights k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    ν ∈ lateValues c ↔ IsCofinal {n | LandsAt k t a c ν n} := by
  refine ⟨d.hits,fun hh => ?_⟩
  obtain ⟨D,hd,he⟩ := exists_ultrafilterDual_ideal_extending _ (heightFr_proper.{u} hh)
  obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed (p.late_regular h) hd
  have heq : ξ = ν := HeightHit.eq_of_trace ⟨D,hd,he,ht⟩ (d.scale p h hh (fun _ hm => hm))
  exact ⟨D,freeHeights_of_extends hd he,heq ▸ ht⟩

structure HeightPalette (k : Point δ → Cardinal.{u}) (t : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) : Prop where
  decoded : DecodedHeights k t a c
  finite : (lateValues c).Finite
  covers : ∃ b, ∀ n ≥ b, ∃ ν ∈ lateValues c, LandsAt k t a c ν n
  reads : ∀ ν, ν ∈ lateValues c ↔ IsCofinal {n | LandsAt k t a c ν n}
  exactTrace : ∀ ν Z, IsCofinal Z → (∀ n ∈ Z, LandsAt k t a c ν n) →
    SpectralTrace (fun n : ULift.{u} ℕ => c (n.down+1)) (heightFr Z) ν ν

theorem DecodedHeights.palette (d : DecodedHeights k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    HeightPalette k t a c := by
  obtain ⟨_,b,hb⟩ := d.cover p h
  refine ⟨d,d.finite p h,⟨b,fun n hn => ?_⟩,fun _ => d.mem_iff p h,
    fun _ _ => d.scale p h⟩
  obtain ⟨v,_,hv⟩ := hb n hn
  exact ⟨v.val,v.property,hv⟩

end InfinitaryCombinatorics.PCF
