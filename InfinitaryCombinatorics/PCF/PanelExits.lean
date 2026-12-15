import InfinitaryCombinatorics.PCF.PanelProfile

/-!
# Uniformly chosen inner laws for all block tests

The quantifier order is one panel V, then each block m, then
almost all j and all sufficiently large n. No countable
intersection is taken in U.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

  {P : ℕ → Set (Point δ)} {r f : ℕ → ℕ} {V : Point δ → Ideal (Point δ)}
  {b : Point δ → Cardinal.{u}} {g : Point δ → Point δ} {l : Point δ}

theorem TerminalPanel.screen (h : TerminalPanel k μ B R i U V b)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw T i U)
    (ht : TerminalDefect k μ U τ) (m : ℕ) :
    U.Eventually fun j => ScreenedRows k i τ (b j) m (V j) := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have hlim := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) hU.strict_limit)
  have hs := hc.singular hg hlim hu (hk i)
  obtain ⟨ρ,hρ,hv⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular h0 (t,0)) hU.ultra
  have hτ : τ.IsRegular := unique_tcf _ hv ht.value ▸ hρ
  have hf := raw_height_trap h0 hp hw hB hU.ultra ht.value
  have he := hf.pure_iterate_exit (h0 i) h0 hw hτ ht.missing m
  apply U.eventually_mono (U.eventually_and h.anchored he)
  rintro j ⟨⟨Y,_,_,hl,hV,ha⟩,hj⟩
  obtain ⟨σ,hσ⟩ := ha.screened_rows h0 hp hc hg hs hB hl hV ht.below hj
  exact unique_tcf _ hσ.1 (h.value j) ▸ hσ

theorem BlockRowsBelow.strict {W : Ideal (Point δ)} (h : BlockRowsBelow k i τ m W)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) W) (length ν)) :
    omegaStep^[m] (k i) < ν := by
  obtain ⟨_,_,hv,a,ha⟩ := h
  obtain ⟨t,ht',_,hle,_⟩ := ha a le_rfl
  exact (((ht'.trans_lt (lt_finStep_succ _ _)).trans_le hle).trans_eq
    (unique_tcf _ hv ht))

def PanelExits (k : Point δ → Cardinal.{u}) (U : Ideal (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (V : Point δ → Ideal (Point δ)) : Prop :=
  ∀ m : ℕ, U.Eventually fun j => BlockRowsBelow k i τ m (V j)

end InfinitaryCombinatorics.PCF
