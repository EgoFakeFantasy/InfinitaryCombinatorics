import InfinitaryCombinatorics.PCF.DecodedHeightLaw

/-!
# Compactness forces finitely many actual terminal labels on the full height axis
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

theorem DecodedHeights.cover (d : DecodedHeights k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    ∃ P : Finset (lateValues c), ∃ b, ∀ n ≥ b,
      ∃ ν ∈ P, LandsAt k t a c ν.val n := by
  let J := heightFr.{u} univ
  let Q (v : lateValues c) (n : ULift.{u} ℕ) := LandsAt k t a c v.val n.down
  have hex : ∃ P : Finset (lateValues c), J.Eventually (finitePredicateUnion Q P) := by
    by_contra hn
    have hp (P : Finset (lateValues c)) : (J.extendBy (finitePredicateUnion Q P)).IsProper := by
      rw [Ideal.extendBy_isProper_iff_not_eventually]
      exact fun hh => hn ⟨P,hh⟩
    obtain ⟨D,hd,he,hb⟩ := exists_ultrafilterDual_ideal_avoiding_eventual_family J Q hp
    have hf := freeHeights_of_extends hd he
    obtain ⟨ν,_,ht⟩ := ultra_tcf_indexed (p.late_regular h) hd
    exact hb ⟨ν,D,hf,ht⟩ (d D hf ν ht)
  obtain ⟨P,b,hb⟩ := hex
  exact ⟨P,b,fun n hn => not_not.mp (hb n hn trivial)⟩

theorem DecodedHeights.hits (d : DecodedHeights k t a c) (hv : ν ∈ lateValues c) :
    IsCofinal {n | LandsAt k t a c ν n} := by
  obtain ⟨L,hl,ht⟩ := hv
  intro b
  by_contra hn
  exact hl.ultra.1.not_eventually_false (L.eventually_mono
    (L.eventually_and (hl.tail b) (d L hl _ ht)) fun n hh => hn ⟨n.down,hh.2,hh.1⟩)

theorem DecodedHeights.finite (d : DecodedHeights k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    (lateValues c).Finite := by
  obtain ⟨P,b,hb⟩ := d.cover p h
  apply ((Finset.finite_toSet P).image Subtype.val).subset
  intro ν hv
  obtain ⟨n,hn,hn'⟩ := d.hits hv b
  obtain ⟨v,hv',hv''⟩ := hb n hn'
  exact ⟨v,hv',hv''.unique hn h.strict⟩

end InfinitaryCombinatorics.PCF
