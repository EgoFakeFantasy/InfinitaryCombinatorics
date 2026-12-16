import InfinitaryCombinatorics.PCF.LastFloorWall

/-!
# What each fixed ultrafilter sees, including both immediately adjacent rows
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {J K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a n d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {f g : Point δ → ℕ}
  {W : Ideal (Point δ × ℕ)}

/-- In the first branch the two jumps can share a middle graph; an
inequality between the two middle heights is not assumed. -/
def AdjacentWalls (k : Point δ → Cardinal.{u}) (i t : Point δ)
    (U : Ideal (Point δ)) (τ : Cardinal.{u}) : Prop :=
  (∃ (ρ ξ ζ : Cardinal.{u}) (f g : Point δ → ℕ), k i < ρ ∧ ρ < horizontalRow k 0 t ∧
    ρ < ξ ∧ ξ ≤ τ ∧ ρ < ζ ∧ ζ ≤ τ ∧ HeightDiverges U f ∧ HeightDiverges U g ∧
    (U.Eventually fun j => f j ≤ g j) ∧
    HasTrueCofinality (frame (pairedRow k (fun j => f j-1)) U) (length ξ) ∧
    HasTrueCofinality (frame (pairedRow k f) U) (length ρ) ∧
    HasTrueCofinality (frame (pairedRow k g) U) (length ρ) ∧
    HasTrueCofinality (frame (pairedRow k (fun j => g j+1)) U) (length ζ)) ∨
  (horizontalRow k 0 t = τ ∧ HasTrueCofinality (frame (rowArray k) (rowRectangle U)) (length τ)) ∨
  (∃ (g : Point δ → ℕ) (ζ : Cardinal.{u}), horizontalRow k 0 t < ζ ∧ ζ ≤ τ ∧
    HeightDiverges U g ∧
    HasTrueCofinality (frame (pairedRow k g) U) (length (horizontalRow k 0 t)) ∧
    HasTrueCofinality (frame (pairedRow k (fun j => g j+1)) U) (length ζ))

theorem WallAlternative.adjacent (z : WallAlternative k i t U τ)
    (hu : U.IsUltrafilterDual) : AdjacentWalls k i t U τ := by
  rcases z with ⟨ρ,hρ,hρ',_,hd⟩|hh|⟨_,_,g,hg⟩
  · obtain ⟨f,g,hf,hg,hfg,ht,ht',ξ,ζ,hξ,hξ',hζ,hζ',h₁,h₂⟩ := hd.adjacent hu
    exact Or.inl ⟨ρ,ξ,ζ,f,g,hρ,hρ',hξ,hξ',hζ,hζ',hf,hg,hfg,h₁,ht,ht',h₂⟩
  · exact Or.inr (Or.inl hh)
  obtain ⟨ζ,hζ,hζ',ht⟩ := hg.next hu (fun _ h => h)
  exact Or.inr (Or.inr ⟨g,ζ,hζ,hζ',hg.diverges,hg.scale,ht⟩)

theorem WallAlternative.endpoint (z : WallAlternative k i t K (horizontalRow k 0 t)) :
    HasTrueCofinality (frame (rowArray k) (rowRectangle K)) (length (horizontalRow k 0 t)) ∨
      ∃ ρ, k i < ρ ∧ ρ < horizontalRow k 0 t ∧ FloorDip k K ρ (horizontalRow k 0 t) := by
  rcases z with ⟨ρ,hρ,hρ',_,hd⟩|hh|hh
  · exact Or.inr ⟨ρ,hρ,hρ',hd⟩
  · exact Or.inl hh.2
  exact (lt_irrefl _ hh.1).elim

end InfinitaryCombinatorics.PCF
