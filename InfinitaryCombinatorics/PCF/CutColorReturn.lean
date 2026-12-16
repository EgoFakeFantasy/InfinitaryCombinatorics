import InfinitaryCombinatorics.PCF.CutColorTest

/-!
# The monochromatic test is equivalent to an actual self-returning law
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {C E D T S : Set (Point δ)}
  {U V J : Ideal (Point δ)} {P : Point δ → Set (Ideal (Point δ))}
  {i j : Point δ} {d a b n : ℕ} {hd : δ.IsRegular} {hu : ℵ₀ < δ}
  {K : Ideal (CutFiber P)} {x : CutFiber P}
theorem cutSelfReturn_iff (h : ∀ x : CutFiber P, x.law.IsUltrafilterDual)
    (hd : δ.IsRegular) (hu : ℵ₀ < δ) : CutSelfReturn P hd hu ↔ CutColorEdge P := by
  refine ⟨CutSelfReturn.edge,fun he => ?_⟩
  obtain ⟨K,hK,hle,hs⟩ := exists_ultrafilterDual_ideal_extending_family
    _ _ (he.compatible (fun x => (h x).1) hd hu)
  refine ⟨K,hK,hle,Ideal.ext fun S => ⟨?_,?_⟩⟩
  · intro ht
    apply K.subset_small (K.union_small ht (hs S))
    intro x hx
    by_cases hn : S x.site
    · exact .inl hn
    exact .inr fun hiff => hn (hiff.mpr (((h x).small_or_compl_small S).resolve_left hx))
  intro ht
  apply K.subset_small (K.union_small ht (hs S))
  intro x hx
  by_cases hn : x.law.Small S
  · exact .inr fun hiff => (h x).not_small_and_compl_small S ⟨hn,hiff.mp hx⟩
  exact .inl hn

end InfinitaryCombinatorics.PCF
