import InfinitaryCombinatorics.PCF.TailJumpForcing

/-!
# Full late-row escape on one cut law with its own terminal value

The three thresholds belong to the missing anchor, the self-tail
of the cut, and the chosen stationary trace. No countable
completeness of the cut law is required.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i j ε : Point δ} {C E T : Set (Point δ)} {U : Ideal (Point δ)}
  {B : Cardinal.{u} → Set (Point δ × ℕ)} {d m n w : ℕ}
  {S : ℕ → Set (Point δ)} {p q : ℕ → ℕ} {A R D X : Set (Point δ)} {γ : Cardinal.{u}}

theorem RowAnchor.all_late (h : RowAnchor μ B j U)
    (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hm : μ.IsSingular) (hb : omegaStep (k i) < μ)
    (hg : StrictMono k) (hc : ContinuousBelow k) (hs : (k i).IsSingular)
    (hw : ∀ j, pseudopower (omegaStep (k j)) = Order.succ (omegaStep (k j)))
    (hB : JechSystem (rowArray k) B) (hC : TracePlateau k μ B C d)
    (hu : CutLaw C i U) (hj : (j,0) ∉ B (horizontalRow k 0 i)) :
    ∃ a ≥ d, ∃ τ, FullRowsOn k U i a τ := by
  obtain ⟨l,hl⟩ := missing_pure_tail hk hw hB hj
  obtain ⟨r,hr⟩ := omegaStep_tail (hk i) (rowArray_regular hk)
    (rowArray_progressive hk hp) (hw i) (r := fun n => (i,n+1)) (fun _ => rfl)
      (hB.generates _)
  let a := max d (max l r)
  obtain ⟨τ,hτ,ht⟩ := ultra_tcf_indexed (a := horizontalRow k 0)
    (fun x => rowArray_regular hk (x,0)) hu.ultra
  have hall (n : ℕ) (hn : a ≤ n) : ∃ ν ≤ τ,
      HasTrueCofinality (frame (pairedRow k (fun _ => n)) U) (length ν) ∧
        finStep (omegaStep (k i)) (n+1) ≤ ν := by
    obtain ⟨ν,_,hv⟩ := ultra_tcf_indexed (a := pairedRow k (fun _ => n))
      (fun t => finStep_regular (hk t) n) hu.ultra
    have hw' := (le_max_right d (max l r)).trans hn
    exact ⟨ν,hC.pure_le_terminal hk hp hB hu ht ((le_max_left _ _).trans hn) hv,hv,
      h.jump hk hp hm hb hg hc hs hB hC hu hv (hl n ((le_max_left _ _).trans hw'))
        (fun m hmn => hr _ (((le_max_right _ _).trans hw').trans hmn))⟩
  refine ⟨a,le_max_left _ _,τ,ht,?_,hall⟩
  refine lt_of_le_of_ne ?_ (fun he =>
    (omegaStep_singular ((hk i).trans (lt_omegaStep _).le)).not_isRegular (he.symm ▸ hτ))
  by_contra! hlt
  obtain ⟨n,hn⟩ := below_omegaStep hlt
  obtain ⟨ν,hv,_,hν⟩ := hall (max a n) (le_max_left _ _)
  exact hn.not_ge ((((finStep_strictMono _).monotone
    (Nat.succ_le_succ (le_max_right a n))).trans hν).trans hv)

theorem missing_anchor_of_jump (hk : ∀ j, ℵ₀ ≤ k j) (hp : ∀ j, #(Point δ) < k j)
    (hB : JechSystem (rowArray k) B) (hu : CutLaw C i U)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hlo : horizontalRow k 0 i < τ) :
    ∃ j ∈ C, j < i ∧ (j,0) ∉ B (horizontalRow k 0 i) := by
  by_contra hn
  apply hlo.not_ge
  apply terminal_le_of_mem hk hp hB hu.ultra ht
  exact U.eventually_mono hu.sites fun l hl => Classical.byContradiction
    (fun hm => hn ⟨l,hl.1,hl.2,hm⟩)

end InfinitaryCombinatorics.PCF
