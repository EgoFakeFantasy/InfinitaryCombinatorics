import InfinitaryCombinatorics.PCF.ClubDefectSquare

/-!
# Choose all inner laws before any finite block

The original law U need not concentrate on any single level.
Only almost all inner laws need an anchor; the default law at
the remaining sites is the original law itself.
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

structure TerminalPanel (k : Point δ → Cardinal.{u}) (μ : Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (R : Set (Point δ))
    (i : Point δ) (U : Ideal (Point δ)) (V : Point δ → Ideal (Point δ))
    (b : Point δ → Cardinal.{u}) : Prop where
  law : ∀ j, CutLaw R i (V j)
  value : ∀ j, HasTrueCofinality (frame (horizontalRow k 0) (V j)) (length (b j))
  anchored : U.Eventually fun j => ∃ C ⊆ R, ∃ d, TracePlateau k μ B C d ∧
    CutLaw C i (V j) ∧ RowAnchor μ B j (V j)

theorem TerraceReflection.panel (h : TerraceReflection k μ B R T)
    (hk : ∀ j, ℵ₀ ≤ k j) (hi : i ∈ T) (hsub : T ⊆ R) (hU : CutLaw T i U) :
    ∃ V b, TerminalPanel k μ B R i U V b := by
  classical
  have aux (j : Point δ) : ∃ W, CutLaw R i W ∧
      (j ∈ T ∩ Iio i → ∃ C ⊆ R, ∃ d, TracePlateau k μ B C d ∧
        CutLaw C i W ∧ RowAnchor μ B j W) := by
    by_cases hj : j ∈ T ∩ Iio i
    · obtain ⟨Y,hy,d,hd,W,hW,ha⟩ := h _ hi _ hj.1 hj.2
      exact ⟨W,hW.enlarge hy,fun _ => ⟨Y,hy,d,hd,hW,ha⟩⟩
    exact ⟨U,hU.enlarge hsub,fun hy => (hj hy).elim⟩
  choose W hW ha using aux
  choose c _ hv using fun j => ultra_tcf_indexed (a := horizontalRow k 0)
    (fun t => rowArray_regular hk (t,0)) (hW j).ultra
  exact ⟨W,c,hW,hv,U.eventually_mono hU.sites ha⟩

theorem TerminalPanel.join (h : TerminalPanel k μ B R i U V b)
    (hu : U.IsUltrafilterDual) : CutLaw R i (U.fubini V) := by
  refine ⟨hu.fubini V (fun j => (h.law j).ultra),?_,?_⟩
  · exact (Ideal.fubini_eventually_iff U V _).mpr (U.eventually_of_forall fun j => (h.law j).sites)
  intro t ht
  exact (Ideal.fubini_eventually_iff U V _).mpr
    (U.eventually_of_forall fun j => (h.law j).finalSeg _ ht)

end InfinitaryCombinatorics.PCF
