import InfinitaryCombinatorics.PCF.ForwardProjection

/-!
# A strictly later receiver for the same terminal defect

The projected cut need not lie in the input club. The named
coordinates come from genuine inner laws at the first cut and
escape every finite block measured from that cut.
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

structure NamedProjection (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u})
    (b : Point δ → Cardinal.{u}) (g : Point δ → Point δ) (l : Point δ) : Prop where
  names : U.Eventually fun j => b j = horizontalRow k 0 (g j) ∧ b j < τ
  moves : ∀ m : ℕ, U.Eventually fun j => omegaStep^[m] (k i) < k (g j)
  cut : CutLaw univ l (U.pushforward g)
  value : TerminalDefect k μ (U.pushforward g) τ
  later : i < l
  bounds : omegaSquareStep (k i) ≤ k l ∧ k l < τ

theorem ExactPanel.project (h : ExactPanel k μ B R i U τ V b)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (he : ∀ ξ < μ, ∃ j, ξ < k j) (hU : U.IsUltrafilterDual)
    (ht : TerminalDefect k μ U τ)
    (hn : U.Eventually fun j => b j = horizontalRow k 0 (g j) ∧ b j < τ) :
    ∃ l, NamedProjection k μ i U τ b g l := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have ht' : TerminalDefect k μ (U.pushforward g) τ :=
    ⟨ht.below,ht.missing,h.push h0 hp hU ht hn⟩
  obtain ⟨x,hx⟩ := terminal_fixed_cut (hU.pushforward g) h0 hg he ht'
    (show U.Eventually (fun j => horizontalRow k 0 (g j) < τ) from
      U.eventually_mono hn fun _ hj => hj.1.symm.trans_lt hj.2)
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ hx.strict_limit
  have hx' (m : ℕ) := hx.strict_above hg (ν := omegaStep^[m] (k i)) (h.moves hn m)
  exact ⟨x,hn,h.moves hn,hx,ht',hg.lt_iff_lt.mp (hx' 0),
    ciSup_le (fun n => (hx' n).le),
    hx.lower hc hg hi (hc.singular hg hi hu (hk x))
      (fun t => rowArray_regular h0 (t,0)) (base_lt_horizontalRow k 0) ht'.value⟩

end InfinitaryCombinatorics.PCF
