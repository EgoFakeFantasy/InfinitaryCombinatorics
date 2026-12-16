import InfinitaryCombinatorics.PCF.SquareLawLadder

/-!
# A true terminal ladder with the ordinary pseudopower, not an enlarged width
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {i j t : Point δ} {E Q T X C : Set (Point δ)} {U : Ideal (Point δ)}
  {V : Point δ → Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {n m : ℕ} {e : ℕ → Point δ} {M : ℕ → Point δ → Prop} {v : ℕ → Point δ → ℕ}
  {β c : ℕ → Cardinal.{u}} {s : ℕ → ℕ} {L : Set ℕ} {A : Set (Point δ)}

/-- Both the Fréchet ladder and the ordinary-width representation
are recorded. In particular the former still lies on X below i. -/
def TerminalSquareCertificate (k : Point δ → Cardinal.{u}) (X : Set (Point δ))
    (i : Point δ) (τ : Cardinal.{u}) : Prop :=
  k i < τ ∧ Represented (k i) (k i).ord.cof τ ∧ τ ≤ pseudopower (k i) ∧
    ∃ e c, StationRowLadder k X i (fun _ _ => True) (fun _ _ => 0) e c ∧ c 0 = τ

theorem TerminalSquareCertificate.atTail (p : TerminalSquareCertificate k X i τ) :
    AtTail (horizontalRow k 0) X i τ := by
  obtain ⟨_,_,_,e,c,q,rfl⟩ := p
  exact q.read (n := 0) (fun _ => rfl)

theorem CutLaw.square_terminal (hU : CutLaw X i U) (h : CutRowData k μ G C)
    (hi : Order.cof (Iio i) = ℵ₀)
    (ht : HasTrueCofinality (frame (horizontalRow k 0) U) (length τ))
    (hgap : ∀ j < i, omegaStep (k j) < k i) :
    ∃ ν ≤ τ, (ν = τ ∨ omegaSquareStep (k i) < ν) ∧ TerminalSquareCertificate k X i ν := by
  obtain ⟨e,c,p,hr,hrep⟩ := hU.square_representations
    (M := fun _ _ => True) (v := fun _ _ => 0) (β := fun _ => τ) h hi
    (fun _ => U.eventually_of_forall (fun _ => trivial)) (fun _ => ht) hgap
  exact ⟨c 0,(hr 0).1,(hr 0).2,(p.regular_over h 0).2,
    (hrep 0).1,(hrep 0).2,e,c,p,rfl⟩

end InfinitaryCombinatorics.PCF
