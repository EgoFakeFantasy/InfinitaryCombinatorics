import InfinitaryCombinatorics.PCF.CutFiber

/-!
# The joint club filter on law-coded fibers
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν : Cardinal.{u}} {k b : Point δ → Cardinal.{u}}
  {C E H S T X Y D Z : Set (Point δ)} {J U V : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n r d : ℕ}
  {i p j : Point δ} {P Q : Point δ → Set (Ideal (Point δ))}
  {𝒜 : Set (Ideal (Point δ))}

def cutFiberIdeal (P : Point δ → Set (Ideal (Point δ))) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) : Ideal (CutFiber P) where
  Small A := ∃ D, IsClub D ∧ ∀ x ∈ fiberRegion P D, ¬ A x
  empty_small := ⟨univ,IsClub.univ,fun _ _ => id⟩
  subset_small := by
    rintro _ _ ⟨D,hD,h⟩ hsub
    exact ⟨_,hD,fun x hx hz => h x hx (hsub x hz)⟩
  union_small := by
    rintro _ _ ⟨D,hD,h⟩ ⟨T,hT,h'⟩
    letI := Cardinal.noMaxOrder hd.aleph0_le
    have hco := cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt hd hu
    refine ⟨_,hD.inter hco hT,?_⟩
    rintro x hx (hs|hs)
    · exact h x (fiberRegion.mono inter_subset_left hx) hs
    exact h' x (fiberRegion.mono inter_subset_right hx) hs

theorem cutFiberIdeal.site (P : Point δ → Set (Ideal (Point δ))) (hd : δ.IsRegular)
    (hu : ℵ₀ < δ) :
    (cutFiberIdeal P hd hu).pushforward CutFiber.site = pressureIdeal P hd hu := by
  refine Ideal.ext fun S => ⟨?_,?_⟩
  · rintro ⟨D,hD,h⟩
    refine ⟨D,hD,?_⟩
    rintro i ⟨hi,V,hV,hV'⟩
    exact h ⟨(i,V),hV⟩ ⟨hi,hV'⟩
  rintro ⟨D,hD,h⟩
  exact ⟨D,hD,fun x hx => h x.site ⟨hx.1,x.law,x.valid,hx.2⟩⟩

end InfinitaryCombinatorics.PCF
