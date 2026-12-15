import InfinitaryCombinatorics.PCF.PanelExits

/-!
# Realize the profile on the original outer ultrafilter

In the nonconstant case the profile can be read in the
original terminal row, with one map defined before m.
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

structure ExactPanel (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (τ : Cardinal.{u})
    (V : Point δ → Ideal (Point δ)) (b : Point δ → Cardinal.{u}) : Prop extends
    TerminalPanel k μ B R i U V b where
  profile_value : HasTrueCofinality (frame b U) (length τ)
  joint_value : HasTrueCofinality (frame (horizontalRow k 0) (U.fubini V)) (length τ)
  cap : ∀ j, b j ≤ τ
  named_below : ∀ j, b j < τ → b j ∈ range (horizontalRow k 0)
  exits : PanelExits k U i τ V

theorem TerminalPanel.exact_panel (h : TerminalPanel k μ B R i U V b)
    (hu : ℵ₀ < δ) (hk : ∀ j, δ < k j) (hc : ContinuousBelow k) (hg : StrictMono k)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hU : CutLaw T i U)
    (ht : TerminalDefect k μ U τ) (hsub : T ⊆ R) (hr : R ⊆ E)
    (hd : DominantTrace k μ B E R) : ExactPanel k μ B R i U τ V b := by
  have h0 (t) := (hu.trans (hk t)).le
  have hp (t) := (mk_ord_toType δ).trans_lt (hk t)
  have htop := (hd _ _ _ (hU.enlarge hsub) ht).2.1
  exact ⟨h,h.profile h0 hp hw hB hU.ultra ht hr htop,h.flatten h0 hp hw hB hU.ultra ht hr htop,
    h.bound hr htop,fun _ => h.named hd htop ht.below,
    fun m => U.eventually_mono (h.screen hu hk hc hg hw hB hU ht m)
      (fun j hj => hj.below (h.bound hr htop j))⟩

theorem ExactPanel.selection (h : ExactPanel k μ B R i U τ V b)
    (hu : U.IsUltrafilterDual) :
    (U.Eventually fun j => b j = τ) ∨
      ∃ g : Point δ → Point δ, U.Eventually fun j =>
        b j = horizontalRow k 0 (g j) ∧ b j < τ := by
  classical
  rcases hu.eventually_or_eventually_not (fun j => b j = τ) with he|hn
  · exact Or.inl he
  have aux (j) : ∃ t, b j ≠ τ → b j = horizontalRow k 0 t := by
    by_cases hj : b j = τ
    · exact ⟨j,fun h' => (h' hj).elim⟩
    obtain ⟨t,ht⟩ := h.named_below _ (lt_of_le_of_ne (h.cap j) hj)
    exact ⟨t,fun _ => ht.symm⟩
  choose f hf using aux
  exact Or.inr ⟨f,U.eventually_mono hn fun j hj =>
    ⟨hf j hj,lt_of_le_of_ne (h.cap j) hj⟩⟩

end InfinitaryCombinatorics.PCF
