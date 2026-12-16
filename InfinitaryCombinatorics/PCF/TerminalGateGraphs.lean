import InfinitaryCombinatorics.PCF.TerminalScreenGate

/-!
# Cofinal prescribed graphs suffice without changing the base law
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

theorem TerminalGate.graph (q : TerminalGate G μ r f) (h : CutRowData k μ G C)
    (hv : V.IsProper) (hc : ∀ ξ < μ, V.Eventually fun j => ξ < k j)
    (g : Point δ → ℕ) (hg : V.Eventually fun j => f j ≤ g j) :
    HasTrueCofinality (frame (pairedRow k g) V) (length (finStep μ (r+1))) ↔
      HasTrueCofinality (frame (horizontalRow k 0) V) (length (finStep μ (r+1))) := by
  exact q.exchange (L := V) (z := fun j => (j,g j+1)) h (mk_ord_toType δ).le hv hc
    (V.eventually_mono hg fun _ hj => Or.inr (Nat.lt_succ_of_le hj))

theorem CutRowData.cofinal_graph_test (h : CutRowData k μ G C)
    (hv : V.IsProper) (hc : ∀ ξ < μ, V.Eventually fun j => ξ < k j) (r : ℕ) :
    HasTrueCofinality (frame (horizontalRow k 0) V) (length (finStep μ (r+1))) ↔
      ∀ b : Point δ → ℕ, ∃ g : Point δ → ℕ, (V.Eventually fun j => b j ≤ g j) ∧
        HasTrueCofinality (frame (pairedRow k g) V) (length (finStep μ (r+1))) := by
  obtain ⟨f,hf⟩ := h.gate r
  constructor
  · intro ht b
    refine ⟨fun j => max (b j) (f j),V.eventually_of_forall fun _ => le_max_left _ _,?_⟩
    exact (hf.graph h hv hc _ (V.eventually_of_forall fun _ => le_max_right _ _)).mpr ht
  intro h'
  obtain ⟨g,hg,ht⟩ := h' f
  exact (hf.graph h hv hc g hg).mp ht

end InfinitaryCombinatorics.PCF
