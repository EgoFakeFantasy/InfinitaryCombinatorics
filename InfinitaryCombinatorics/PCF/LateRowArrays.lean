import InfinitaryCombinatorics.PCF.UncappedLateRows

/-!
# Unconditional alternative for a small missing value

Either it overtops the specified block or one inner law
overtops it simultaneously in the terminal row and all late
positive rows. Both values are genuine true cofinalities.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Ideal (Point δ)} {σ : Cardinal.{u}}

def AllRowsAbove (k : Point δ → Cardinal.{u}) (τ : Cardinal.{u})
    (V : Ideal (Point δ)) : Prop :=
  ∃ σ > τ, HasTrueCofinality (frame (horizontalRow k 0) V) (length σ) ∧
    ∃ a : ℕ, ∀ n ≥ a, ∃ ν, τ < ν ∧ ν ≤ σ ∧
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length ν)

theorem TerraceReflection.above (h : TerraceReflection k μ B C D)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hi : i ∈ D) (hU : CutLaw D i U)
    (ht : TerminalDefect k μ U τ) (hlt : τ ≤ omegaSquareStep (k i)) :
    U.Eventually fun j => ∃ V, CutLaw C i V ∧ RowAnchor μ B j V ∧ AllRowsAbove k τ V := by
  have h0 (t) := (hu.trans (hk t)).le
  obtain ⟨ρ,hρ,hv⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular h0 (t,0)) hU.ultra
  have hτ : τ.IsRegular := unique_tcf _ hv ht.value ▸ hρ
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hU.strict_limit)
  have hω := (h0 i).trans_lt (hU.lower hc hg hlim (hc.singular hg hlim hu (hk i))
    (fun t => rowArray_regular h0 (t,0)) (base_lt_horizontalRow k 0) ht.value)
  obtain ⟨m,hm⟩ : ∃ m : ℕ, τ ≤ omegaStep^[m] (k i) := by
    by_contra! hn
    let a (m : ULift.{u} ℕ) := omegaStep^[m.down] (k i)
    have hsup : (⨆ m, a m) < τ := iSup_lt_of_lt_cof_ord
      (by simpa only [mk_uLift,mk_nat,lift_aleph0,hτ.cof_ord] using hω) (fun m => hn m.down)
    exact hlt.not_gt (lt_of_le_of_lt (ciSup_le fun n =>
      le_ciSup (f := a) Cardinal.bddAbove_of_small (ULift.up n)) hsup)
  apply U.eventually_mono (h.screens hu hk hc hg hw hB hi hU ht m)
  rintro j ⟨W,hW,ha,σ,hs⟩
  obtain ⟨hl,hr⟩ := hs.above_of_short hm
  exact ⟨W,hW,ha,σ,hl,hs.1,hr⟩

theorem AllRowsAbove.not_top (h : AllRowsAbove k τ V) (hv : CutLaw E i V)
    (htop : PrefixTop k E i τ) : False := by
  obtain ⟨σ,hs,ht,_⟩ := h
  exact hs.not_ge (htop.2 _ (hv.on_prefix ht))

end InfinitaryCombinatorics.PCF
