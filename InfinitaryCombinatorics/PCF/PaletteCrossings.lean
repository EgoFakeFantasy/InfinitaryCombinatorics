import InfinitaryCombinatorics.PCF.PaletteSeparation

/-!
# Opposite jumps between consecutive actual fixed-row readings on the same ladder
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

def HeightCrossings (c : ℕ → Cardinal.{u}) (ν : Cardinal.{u}) : Prop :=
  IsCofinal {n | c (n+1) < ν ∧ ν < c (n+2)} ∧
    IsCofinal {n | ν < c (n+1) ∧ c (n+2) < ν}

theorem cofinal_step_boundary {P : ℕ → Prop}
    (hp : IsCofinal {n | P n}) (hn : IsCofinal {n | ¬ P n}) :
    IsCofinal {n | P n ∧ ¬ P (n+1)} := by
  intro b
  obtain ⟨n,hn',hb⟩ := hp b
  obtain ⟨m,hm,hmin⟩ := hn n
  by_contra hbad
  apply hm
  clear hm
  induction m,hmin using Nat.le_induction with
  | base => exact hn'
  | succ m hm' ih =>
    exact Classical.byContradiction fun hx => hbad ⟨m,⟨ih,hx⟩,hb.trans hm'⟩

theorem HeightPalette.crossings (w : HeightPalette k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hν : ν ∈ lateValues c) (hτ : τ ∈ lateValues c) (hlt : ν < τ) :
    HeightCrossings c ν := by
  obtain ⟨hv,hu,r,hr⟩ := w.separated p h hν hτ hlt
  have hu' : IsCofinal {n | ¬ c (n+1) < ν} := by
    intro b
    obtain ⟨n,hn,hb⟩ := hu b
    exact ⟨n,not_lt_of_gt hn,hb⟩
  have hv' : IsCofinal {n | ¬ ν < c (n+1)} := by
    intro b
    obtain ⟨n,hn,hb⟩ := hv b
    exact ⟨n,not_lt_of_gt hn,hb⟩
  constructor
  · intro b
    obtain ⟨n,⟨hn,hn'⟩,hb⟩ := cofinal_step_boundary hv hu' (max b r)
    exact ⟨n,⟨hn,(le_of_not_gt hn').lt_of_ne (hr (n+1) (by omega)).symm⟩,le_of_max_le_left hb⟩
  intro b
  obtain ⟨n,⟨hn,hn'⟩,hb⟩ := cofinal_step_boundary hu hv' (max b r)
  exact ⟨n,⟨hn,(le_of_not_gt hn').lt_of_ne (hr (n+1) (by omega))⟩,le_of_max_le_left hb⟩

theorem HeightPalette.least_or_cross (w : HeightPalette k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (z : RowThreshold k t c σ) :
    PersistentLanding k t a c σ univ ∨ HeightCrossings c σ := by
  by_cases hv : ∃ ν ∈ lateValues c, σ < ν
  · obtain ⟨ν,hν,hl⟩ := hv
    exact Or.inr (w.crossings p h z.least.1 hν hl)
  obtain ⟨b,hb⟩ := w.covers
  refine Or.inl ⟨b,fun n hn _ => ?_⟩
  obtain ⟨ν,hν,hh⟩ := hb n hn
  have he : σ = ν := le_antisymm (z.least.2 hν) (le_of_not_gt fun hl => hv ⟨ν,hν,hl⟩)
  exact he.symm ▸ hh

end InfinitaryCombinatorics.PCF
