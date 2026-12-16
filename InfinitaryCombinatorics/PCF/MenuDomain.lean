import InfinitaryCombinatorics.PCF.MenuRealize

/-!
# Pointwise identity on every active site and the complete original-variable gap
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {r : ℕ → ℕ} {h t : Point δ → ℕ} {g : ℕ → Point δ → Ordinal.{u}}
  {p y y' : Point δ → Cardinal.{u}} {D : Point δ → Ideal (Point δ)}
  {d : ℕ → ProfileRequest k e x L c a R} {M : Set ℕ}
  {η : ℕ → Point δ → Cardinal.{u}} {u : Point δ → ℕ}
  {V : Set (Point δ)} {F : Cardinal.{u} → Set ((Point δ × ℕ) ⊕ (Point δ × ℕ))}

theorem WholeMenu.real
    (w : WholeMenu k i a g r e x q Y Z u V t F N)
    {l : Point δ} (hl : l ∈ menuSites V q t m) :
    l ∈ Z ∧ m ≤ u (q l) ∧ menuData k g (menuLow m l) = (g m l).cof ∧
      δ < (g m l).cof ∧ (g m l).cof < k l ∧ k l < k i := by
  obtain ⟨hz,hu,⟨he,h₁,h₂⟩,_⟩ := MenuEvent.actual w.budget hl
  exact ⟨hz,hu,he,h₁,h₂,w.below _ (w.budget.sub hl.1)⟩

theorem WholeMenu.raw_gap
    (w : WholeMenu k i a g r e x q Y Z u V t F N)
    (hχ : k i < τ) (hτ : τ ≤ Order.succ (omegaStep (k i))) :
    ¬OnSupport (menuData k g) (menuOriginals V q t a) τ := by
  refine w.atlas.matrix.gap w.cover ?_ hχ hτ
  intro y hy
  obtain ⟨m,l,hl,rfl⟩ := mem_iUnion.mp hy
  exact (MenuEvent.actual w.budget hl).2.2.2.2

end InfinitaryCombinatorics.PCF
