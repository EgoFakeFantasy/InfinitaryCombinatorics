import InfinitaryCombinatorics.PCF.ThresholdBound

/-!
# A single row-adaptive Fubini test gives both signs on the original ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

theorem FirstGapLadder.switched_screen (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hl : FreeHeights L)
    (ht : HasTrueCofinality (frame (fun n : ULift.{u} ℕ => c (n.down+1)) L) (length ν)) :
    L.Eventually (fun n => ((Ideal.finiteSet ℕ).pushforward e).Eventually
      fun j => (j,a+n.down+1) ∈ G ν) ∧
    ∀ ξ < ν, L.Eventually (fun n => ((Ideal.finiteSet ℕ).pushforward e).Eventually
      fun j => (j,a+n.down+1) ∉ G ξ) := by
  have hj := Ideal.finiteSet_isProper.pushforward e
  constructor
  · apply switchedRows.descend hj
    intro W hw he
    have hu := hl.ultra.fubini _ (switchedRows.ultra hw a)
    have hh := ultra_generator (rowArray_regular h.aleph) (rowArray_progressive h.aleph h.size)
      (h.system.generates ν) hu (p.switched_read h hl ht hw he)
    exact (hu.small_or_compl_small _).resolve_left hh
  intro ξ hξ
  apply switchedRows.descend hj
  intro W hw he
  have hu := hl.ultra.fubini _ (switchedRows.ultra hw a)
  have hm : (L.fubini (switchedRows a W)).Small (G ξ) :=
    (hu.small_iff_not_eventually _).mpr fun hi =>
      hξ.not_ge (h.system.tcf_le_of_mem hu (p.switched_read h hl ht hw he) hi)
  exact (L.fubini (switchedRows a W)).subset_small hm fun _ hh => not_not.mp hh

theorem RowThreshold.misses (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) (hρ : ρ < σ) :
    ∃ b, ∀ m ≥ b, ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => (j,m+1) ∉ G ρ := by
  have hh : (heightFr.{u} univ).Eventually (fun n => ((Ideal.finiteSet ℕ).pushforward e).Eventually
      fun j => (j,a+n.down+1) ∉ G ρ) := by
    apply heightSlab.descend
    intro D hd he
    obtain ⟨ξ,_,ht⟩ := ultra_tcf_indexed (p.late_regular h) hd
    have hf := freeHeights_of_extends hd he
    exact (p.switched_screen h hf ht).2 _ (hρ.trans_le (z.least.2 ⟨D,hf,ht⟩))
  obtain ⟨b,hb⟩ := hh
  refine ⟨a+b,fun m hm => ?_⟩
  have hh' := not_not.mp (hb (m-a) (by omega) (mem_univ _))
  simpa only [Nat.add_sub_of_le (show a ≤ m by omega)] using hh'

def thresholdHeights (e : ℕ → Point δ) (a : ℕ) (H : Set (Point δ × ℕ)) : Set ℕ :=
  {n | ((Ideal.finiteSet ℕ).pushforward e).Eventually fun j => (j,a+n+1) ∈ H}

theorem RowThreshold.cofinal (z : RowThreshold k t c σ)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C) :
    IsCofinal (thresholdHeights e a (G σ)) := by
  obtain ⟨D,hd,ht⟩ := z.least.1
  have hh := (p.switched_screen h hd ht).1
  intro n
  by_contra hn
  exact hd.ultra.1.not_eventually_false
    (D.eventually_mono (D.eventually_and hh (hd.tail n))
      fun y hy => hn ⟨y.down,hy.1,hy.2⟩)

end InfinitaryCombinatorics.PCF
