import InfinitaryCombinatorics.PCF.TerminalPlateauLaws

/-!
# Unbounded fixed-height agreement returns to the original terminal row
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem CutRowData.return_of_screens (h : CutRowData k μ G C)
    (hv : V.IsProper) (hc : ∀ ξ < μ, V.Eventually fun j => ξ < k j)
    (hs : V.Eventually fun j => ∀ b : ℕ, ∃ n ≥ b,
      LabelScreen G μ (finStep μ (r+1)) (j,n+1)) :
    HasTrueCofinality (frame (horizontalRow k 0) V) (length (finStep μ (r+1))) := by
  apply (h.top_screen (z := fun j => (j,0)) (mk_ord_toType δ).le hv hc r).mpr
  refine V.eventually_mono hs ?_
  intro j hj
  obtain ⟨d,hd⟩ := h.screen_limit j r
  obtain ⟨n,hn,ht⟩ := hj d
  exact (hd n hn).mp ht

theorem CutRowData.countable_return (h : CutRowData k μ G C)
    (hv : V.IsProper) (hc : ∀ ξ < μ, V.Eventually fun j => ξ < k j)
    (hσ : ∀ A : ℕ → Point δ → Prop, (∀ n, V.Eventually (A n)) →
      V.Eventually (fun j => ∀ n, A n j))
    (hh : ∀ n, ∃ g : Point δ → ℕ, (V.Eventually fun j => n ≤ g j) ∧
      HasTrueCofinality (frame (pairedRow k g) V) (length (finStep μ (r+1)))) :
    HasTrueCofinality (frame (horizontalRow k 0) V) (length (finStep μ (r+1))) := by
  choose g hg ht using hh
  have he (n : ℕ) : V.Eventually fun j => n ≤ g n j ∧
      LabelScreen G μ (finStep μ (r+1)) (j,g n j + 1) :=
    V.eventually_and (hg n) ((h.top_screen (z := fun j => (j,g n j + 1))
      (mk_ord_toType δ).le hv hc r).mp (ht n))
  apply h.return_of_screens hv hc
  exact V.eventually_mono (hσ _ he) fun j hj n => ⟨g n j,hj n⟩

end InfinitaryCombinatorics.PCF
