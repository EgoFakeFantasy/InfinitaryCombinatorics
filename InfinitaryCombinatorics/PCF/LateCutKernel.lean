import InfinitaryCombinatorics.PCF.SecondCutDifference

/-!
# One fixed choice of the inner cut laws after a single stationary thinning
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
  {L : Type u} {c : Point δ → L} {R : Set (Point δ) → Set (Point δ)}
  {W : Point δ → Ideal (Point δ)} {s : ℕ → Point δ → Point δ} {l : ℕ}
structure LateCutKernel (k : Point δ → Cardinal.{u}) (E T : Set (Point δ))
    (a : ℕ) (W : Point δ → Ideal (Point δ)) : Prop where
  ultra : ∀ j, (W j).IsUltrafilterDual
  actual : ∀ j ∈ T, W j ∈ HighContact k E a j

theorem lateFront.kernel (hd : δ.IsRegular) (hu : ℵ₀ < δ)
    (hs : T ⊆ lateFront k E) (ht : PcfProject.Stationary T) :
    ∃ S ⊆ T, PcfProject.Stationary S ∧ ∃ a W, LateCutKernel k E S a W := by
  classical
  obtain ⟨a,S,hS,hst,hf⟩ := station_constant_nat hd hu ht
    (fun j a => ∃ U, U ∈ HighContact k E a j) (fun j hj => by
      obtain ⟨U,a,hU⟩ := lateFront.mem_iff.mp (hs hj)
      exact ⟨a,U,hU⟩)
  obtain ⟨j,hj⟩ := stationary_nonempty hst
  obtain ⟨V,hV⟩ := hf j hj
  have h (i : Point δ) : ∃ U : Ideal (Point δ),
      U.IsUltrafilterDual ∧ (i ∈ S → U ∈ HighContact k E a i) := by
    by_cases hi : i ∈ S
    · obtain ⟨U,hU⟩ := hf i hi
      exact ⟨U,hU.1.ultra,fun _ => hU⟩
    exact ⟨V,hV.1.ultra,fun hh => (hi hh).elim⟩
  choose W hw hw' using h
  exact ⟨S,hS,hst,a,W,hw,hw'⟩

end InfinitaryCombinatorics.PCF
