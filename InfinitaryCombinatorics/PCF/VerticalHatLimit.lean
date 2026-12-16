import InfinitaryCombinatorics.PCF.GlobalFiniteScreen

/-!
# Each fixed genuine hat agrees with its terminal test at late heights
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

theorem CutRowData.hat_limit (h : CutRowData k μ G C) (j : Point δ) (ν : Cardinal.{u}) :
    ∃ d : ℕ, ∀ n ≥ d, (j,n+1) ∈ G ν ↔ (j,0) ∈ G ν := by
  classical
  have hr := rowArray_regular h.aleph
  have hp := rowArray_progressive h.aleph (fun i => (mk_ord_toType δ).trans_lt (h.large i))
  by_cases he : (j,0) ∈ G ν
  · obtain ⟨d,hd⟩ := omegaStep_tail (h.aleph j) hr hp (h.vertical j)
      (r := fun n => (j,n+1)) (fun _ => rfl) (h.system.generates _)
    exact ⟨d,fun n hn => ⟨fun _ => he,fun _ => h.system.transitive _ (j,0) he (hd n hn)⟩⟩
  have ha : ∃ d : ℕ, ∀ n ≥ d, (j,n+1) ∉ G ν := by
    by_contra! ho
    apply he
    apply (h.system.closed _).subset
    exact omegaStep_support (h.aleph j) hr (h.vertical j)
      (r := fun n => (j,n+1)) (fun _ => rfl) ho
  obtain ⟨d,hd⟩ := ha
  exact ⟨d,fun n hn => iff_of_false (hd n hn) he⟩

end InfinitaryCombinatorics.PCF
