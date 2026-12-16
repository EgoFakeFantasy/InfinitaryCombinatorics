import InfinitaryCombinatorics.PCF.TerminalPanelTest

/-!
# A law-free expression for all reservoir projections, with no cutoff change
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {H : Point δ → ℕ → Point δ → Prop}
  {R : Set (Point δ)} {l : Point δ} {s : Point δ → Point δ}
def missesHats (k : Point δ → Cardinal.{u})
    (G : Cardinal.{u} → Set (Point δ × ℕ)) (i : Point δ) (n : ℕ) (j : Point δ) : Prop :=
  (j,n+1) ∉ cutHats k G i

def panelFront (E : Set (Point δ)) (H : Point δ → ℕ → Point δ → Prop)
    (a : ℕ) (T : Set (Point δ)) : Set (Point δ) :=
  {i | Order.cof (Iio i) = ℵ₀ ∧ ∀ b, i ∈ panelSites E H a b T}

theorem CutRowData.contact_sites (h : CutRowData k μ G C)
    (q : TracePlateau k μ G E d) (hd : δ.IsRegular) (ha : d ≤ a) (hp : 0 < a)
    (T : Set (Point δ)) :
    clubSites (HighContact k E a) T = panelFront E (missesHats k G) a T := by
  ext i
  change (∃ U, (CutLaw E i U ∧ Order.cof (Iio i) = ℵ₀ ∧
    ∃ τ, FullRowsOn k U i a τ) ∧ U.Eventually T) ↔
      Order.cof (Iio i) = ℵ₀ ∧ ∀ b, i ∈ panelSites E (missesHats k G) a b T
  rw [panelSites_iff]
  constructor
  · rintro ⟨U,⟨w,hi,hs⟩,ht⟩
    exact ⟨hi,U,w,ht,(h.full_iff q hd ha hp w).mp hs⟩
  rintro ⟨hi,U,w,ht,hs⟩
  exact ⟨U,⟨w,hi,(h.full_iff q hd ha hp w).mpr hs⟩,ht⟩

end InfinitaryCombinatorics.PCF
