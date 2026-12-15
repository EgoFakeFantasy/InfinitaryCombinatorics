import InfinitaryCombinatorics.PCF.PureBlockRead

/-!
# Arbitrarily distant recipients of actual constant-height rows

The cofinal source set and its height threshold can depend on
the finite number of ω-blocks to clear. The strict upper bound is
the original illegal value, not the value of a changed terminal law.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i : Point δ} {C X : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)}

def PureEscapeWindow (k : Point δ → Cardinal.{u}) (C : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) (m : ℕ) : Prop :=
  ∃ X ⊆ C ∩ Iio i, i ∈ StrictLimitPoints X ∧
    ∃ d, ∀ n ≥ d, ∀ V, CutLaw X i V → ∀ ν,
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) V) (length ν) →
        ν < τ ∧ ∃ t, omegaStep^[m] (k i) ≤ k t ∧ finStep (k t) (n+1) = ν

theorem CutLaw.pure_escape_window (h : CutLaw C i U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hc : ContinuousBelow k) (hg : StrictMono k)
    (hx : i ∈ StrictLimitPoints C) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hr : ∀ n : ℕ, ∀ ρ < μ, OnSupport (fun j => finStep (k j) (n+1)) C ρ →
      ρ ∈ range (fun j => finStep (k j) (n+1)))
    (hcf : Order.cof (Iio i) ≠ ℵ₀) (hlt : τ < μ)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hn : τ ∉ range (horizontalRow k 0))
    (m : ℕ) : PureEscapeWindow k C i τ m := by
  obtain ⟨B,hB⟩ := jech_9_5 (rowArray_regular hk) (rowArray_progressive hk hp)
  have hf := raw_height_trap hk hp hw hB h.ultra ht
  obtain ⟨τ',hτ',hτ⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun j => rowArray_regular hk (j,0)) h.ultra
  have hh := hf.pure_iterate_exit (hk i) hk hw (unique_tcf _ hτ ht ▸ hτ') hn m
  have hgood : U.Eventually fun j => ∃ d, ∀ n ≥ d,
      BlockScreen k B τ (k i) (omegaStep^[m] (k i)) j n := by
    apply U.eventually_mono (U.eventually_and hf.enter hh)
    rintro j ⟨⟨d,hd⟩,⟨l,hl⟩⟩
    exact ⟨max d l,fun n hn => ⟨hd n ((le_max_left _ _).trans hn),
      hl n ((le_max_right _ _).trans hn)⟩⟩
  obtain ⟨X,hX,ha,d,hd⟩ := h.bound_fibre hx.1 hcf hgood
  obtain ⟨l,hl⟩ := bounded_finStep_height τ
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx)
  refine ⟨X,hX,ha,max d l,?_⟩
  intro n hle V hv ν hν
  obtain ⟨hcap,t,ht',heq⟩ := hv.read_screen hk hp hc hg hi hs
    (fun n ρ hρ hsup => hr n ρ hρ (hsup.mono (fun _ hj => (hX hj).1)))
    hB hlt (hd n ((le_max_left _ _).trans hle)) hν
  exact ⟨lt_of_le_of_ne hcap (fun e => hl n ((le_max_right _ _).trans hle) _ (heq.trans e)),
    t,ht',heq⟩

end InfinitaryCombinatorics.PCF
