import InfinitaryCombinatorics.PCF.HeightMonochrome

/-!
# A strict order gap separates any two recurrent height colours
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

theorem LandsAt.below (hv : LandsAt k t a c ν d) : c (d+1) < ν := by
  obtain ⟨s,_,hs,he⟩ := hv
  exact (hs.trans_lt (finStep_lt_omegaStep _ _)).trans ((Order.lt_succ _).trans_eq he)

theorem LandsAt.above (hv : LandsAt k t a c ν d)
    {m : ℕ} (hm : 0 < m) (hw : LandsAt k t a c τ m)
    (h : CutRowData k μ G C) (hlt : ν < τ) : ν < c (m+1) := by
  obtain ⟨s,_,_,he⟩ := hv
  obtain ⟨q,_,hq,hq'⟩ := hw
  have hlo : omegaStep (k s) ≤ k q := by
    by_contra! hx
    exact hlt.not_ge (hq'.symm.trans_le
      ((Order.succ_le_succ (omegaStep_le hx (omegaStep_singular (h.aleph s)))).trans_eq he))
  refine he.symm.trans_lt (((Order.succ_le_succ hlo).trans_lt ?_).trans_eq hq.symm)
  exact finStep_strictMono (k q) (show 1 < a+m+1 by omega)

theorem HeightPalette.separated (w : HeightPalette k t a c)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hν : ν ∈ lateValues c) (hτ : τ ∈ lateValues c) (hlt : ν < τ) :
    IsCofinal {n | c (n+1) < ν} ∧ IsCofinal {n | ν < c (n+1)} ∧
      ∃ b, ∀ n ≥ b, c (n+1) ≠ ν := by
  have hv := (w.reads ν).mp hν
  have hu := (w.reads τ).mp hτ
  refine ⟨fun b => ?_,fun b => ?_,?_⟩
  · obtain ⟨n,hn,hb⟩ := hv b
    exact ⟨n,LandsAt.below hn,hb⟩
  · obtain ⟨n,hn,_⟩ := hv b
    obtain ⟨m,hm,hb⟩ := hu (b+1)
    exact ⟨m,LandsAt.above hn (by omega : 0 < m) hm h hlt,by omega⟩
  obtain ⟨b,hb⟩ := w.covers
  obtain ⟨r,hr⟩ := p.avoid_label ν
  refine ⟨max b r,fun n hn => ?_⟩
  obtain ⟨_,_,s,_,hs,_⟩ := hb _ (le_of_max_le_left hn)
  exact hr _ (le_of_max_le_right hn) (hs.trans_lt (finStep_lt (h.below s) h.singular _))

end InfinitaryCombinatorics.PCF
