import InfinitaryCombinatorics.PCF.FloorCharacter

/-!
# Compare the actual values and the address labels on exactly the same law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ χ τ ν : Cardinal.{u}} {I A : Type u} {K : Ideal I}
  {u₀ : A → Cardinal.{u}} {B : Cardinal.{u} → Set A} {d : ℕ → A}
  {p p' : I → A} {r : I → ℕ} {n m : ℕ}

theorem FloorVisit.compare (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) :
    HasTrueCofinality (frame (u₀ ∘ p) K) (length τ) ↔
      HasTrueCofinality (frame (fun x => finStep χ (r x+1)) K) (length τ) := by
  have he : (fun x => finStep χ (r x+1)) = u₀ ∘ (d ∘ r) := funext fun x => (w.mark _).symm
  rw [he, v.read_iff w, (w.marked (r := r) v.proper v.small).read_iff w]

end InfinitaryCombinatorics.PCF
