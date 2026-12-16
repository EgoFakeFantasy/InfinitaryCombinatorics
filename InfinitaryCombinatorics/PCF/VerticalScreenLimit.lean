import InfinitaryCombinatorics.PCF.VerticalHatLimit

/-!
# At each site take a finite maximum of the necessary height floors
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

theorem CutRowData.hat_list (h : CutRowData k μ G C) (j : Point δ) (r : ℕ) :
    ∃ d : ℕ, ∀ n ≥ d, ∀ s < r,
      (j,n+1) ∈ G (finStep μ (s+1)) ↔ (j,0) ∈ G (finStep μ (s+1)) := by
  induction r with
  | zero => exact ⟨0,fun _ _ _ h' => (Nat.not_lt_zero _ h').elim⟩
  | succ r ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := h.hat_limit j (finStep μ (r+1))
    refine ⟨max d e,?_⟩
    intro n hn s hs
    rcases (Nat.le_of_lt_succ hs).eq_or_lt with rfl|ht
    · exact he n ((le_max_right _ _).trans hn)
    exact hd n ((le_max_left _ _).trans hn) s ht

theorem CutRowData.screen_limit (h : CutRowData k μ G C) (j : Point δ) (r : ℕ) :
    ∃ d : ℕ, ∀ n ≥ d, LabelScreen G μ (finStep μ (r+1)) (j,n+1) ↔
      LabelScreen G μ (finStep μ (r+1)) (j,0) := by
  obtain ⟨d,hd⟩ := h.hat_list j (r+1)
  refine ⟨d,?_⟩
  intro n hn
  refine and_congr (hd n hn r (Nat.lt_succ_self _)) ?_
  refine forall_congr' fun ν => forall_congr' fun hv => forall_congr' fun hu => ?_
  obtain ⟨s,rfl⟩ := mem_finStep_interval hv (le_of_lt hu)
  exact not_congr (hd n hn s s.isLt)

end InfinitaryCombinatorics.PCF
