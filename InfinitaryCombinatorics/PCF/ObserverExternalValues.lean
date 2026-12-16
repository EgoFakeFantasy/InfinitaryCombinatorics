import InfinitaryCombinatorics.PCF.ObserverColourMaximum

/-!
# Exact maxima on the whole original eligible prefix
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j : Point δ} {E Q T S A C D H : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : Point δ → Point δ}
  {n m r d : ℕ} {p : ℕ → ℕ} {P : ℕ → Set (Point δ)}
  {x : ℕ → Point δ} {L : Ideal (ULift.{u} ℕ)} {Z : Set ℕ}
  {W : Ideal (Point δ × ℕ)} {y : Point δ × ℕ} {X : Set (Point δ)}
  {z : Point δ → ℕ → Point δ × ℕ}
  {l t : Point δ} {a : ℕ → Point δ} {r' : Point δ × ℕ}
  {I : Type u} {K : Ideal I} {e : I → Point δ} {d' : I → ℕ}
  {R : Set (Point δ × ℕ)}
  {J : Ideal I}
  {Y : Set (Point δ)} {F : Set ℕ} {s : ℕ → ℕ}
  {L' M : Set (Point δ)} {w : ℕ → Cardinal.{u}}
/-- The upper bound is over the entire prefix, not just the cut laws.
The attainment certificate is a tail law on that very same source. -/
structure ObservedMaximum (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (E : Set (Point δ))
    (i : Point δ) (n : ℕ) (ν : Cardinal.{u}) : Prop where
  over : k i < ν
  tail : ∃ W, CutLaw (terminalFloor k G E n) i W ∧
    HasTrueCofinality (frame (pairedRow k (fun _ => n)) W) (length ν)
  maximum : ∀ ξ, OnSupport (pairedRow k (fun _ => n))
    (terminalFloor k G E n ∩ Iio i) ξ → ξ ≤ ν

theorem ObserverCut.maximum (h : ObserverCut k μ G E S H d t i τ)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hg : StrictMono k) (hc : ContinuousBelow k)
    (hn : d < n) (hU : CutLaw H i U)
    (hw : ∀ q, HasTrueCofinality (frame (pairedRow k (fun _ => q)) U) (length (w q)))
    (hm : m ∈ observedHeights k G E S n)
    (hmax : ∀ q ∈ observedHeights k G E S n, w q ≤ w m) :
    ObservedMaximum k G E i n (w m) := by
  have h0 j := (hu.trans (hk j)).le
  have hp j := (mk_ord_toType δ).trans_lt (hk j)
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ _) h.limit)
  have hlo := hU.lower hc hg hi (hc.singular hg hi hu (hk i))
    (fun j => finStep_regular (h0 j) m) (fun _ => lt_finStep_succ _ _) (hw m)
  refine ⟨hlo,h.attain h0 hp hn hm hU (hw m),?_⟩
  intro ξ hs
  rcases lt_or_ge ξ (k i) with hξ|hξ
  · exact (hξ.trans hlo).le
  obtain ⟨q,hq,hq',_⟩ := h.label_cover h0 hp hn hU hw hs hξ
  exact hq'.trans (hmax q hq)

end InfinitaryCombinatorics.PCF
