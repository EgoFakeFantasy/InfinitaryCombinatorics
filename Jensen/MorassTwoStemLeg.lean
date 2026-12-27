import MorassTwoSplitRail

/-! # The prefixes and connecting arrows of one horizontal arrow

At an intervening level the first factor is unique by agreement
at the final image. Keep all connecting arrows compatible with
these first factors. The last level itself is allowed.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

variable {D' U' V' L' R' E' F' A' B' C' T' W' : M.Domain}

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

set_predicate Stem_d / morassTwoStem_m (F κ ξ d a f) in M :=
  ⟪Leg_d(F,κ,a,f) ∧ ((Same_d(a,ξ) ∧ Same_d(f,d)) ∨
    ∃ n, Leg_d(F,a,ξ,n) ∧ Product_d(f,n,d))⟫

set_predicate StemLeg_d / morassTwoStemLeg_m (F κ ξ d a b m) in M :=
  ⟪Leg_d(F,a,b,m) ∧ ∃ f g, Stem_d(F,κ,ξ,d,a,f) ∧ Stem_d(F,κ,ξ,d,b,g) ∧
    Product_d(f,m,g)⟫

theoremₛ Stem_d.last (d₀ : Leg_d F κ ξ d) : Stem_d F κ ξ d ξ d :=
  ⟨d₀,.inl ⟨rfl,rfl⟩⟩

theoremₛ Stem_d.le (u : Stem_d F κ ξ d a f) : Le_d a ξ := by
  rcases u.2 with h|⟨_,p,_⟩
  · exact .inl h.1
  exact .inr p.1

theoremₛ Stem_d.exists_at (st : Stage Z F N) (ξn : M.mem ξ N) (d₀ : Leg_d F κ ξ d)
    (ka : M.mem κ a) (aξ : Le_d a ξ) : ∃ f, Stem_d F κ ξ d a f := by
  rcases aξ with rfl|l
  · exact ⟨_,Stem_d.last d₀⟩
  obtain ⟨_,_,p,w,h⟩ := st.factor ξn ka l d₀
  exact ⟨_,p,.inr ⟨_,w,h⟩⟩

theoremₛ Stem_d.unique (u : Stem_d F κ ξ d a f) (v : Stem_d F κ ξ d a g)
    (st : Stage Z F N) (ξn : M.mem ξ N) (d₀ : Leg_d F κ ξ d) : f = g := by
  rcases u.2 with ⟨rfl,rfl⟩|⟨m,p,h⟩
  · rcases v.2 with ⟨_,e⟩|⟨_,r,_⟩
    · exact Eq.symm e
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ r.1).elim
  rcases v.2 with ⟨rfl,_⟩|⟨n,r,k⟩
  · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ p.1).elim
  have an' := st.down ξn p.1
  obtain ⟨_,_,ca⟩ := st.cell an'
  obtain ⟨_,_,ck⟩ := st.cell (st.down ξn d₀.1)
  apply (st.arrow an' ck ca u.1).ext Z (st.arrow an' ck ca v.1)
  intro i x y ix iy
  obtain ⟨_,e⟩ := st.get ξn p (st.bounds an' u.1 ix).2
  obtain ⟨_,b⟩ := st.get ξn r (st.bounds an' v.1 iy).2
  obtain rfl := st.value ξn d₀ (h _ _ _ ix e) (k _ _ _ iy b)
  exact st.uniq ξn ⟨_,p,e⟩ ⟨_,r,b⟩

theoremₛ TailFactor_d.stem (p₀ : TailFactor_d F κ ξ d a f m) (d₀ : Leg_d F κ ξ d) :
    Stem_d F κ ξ d a f ∧ StemLeg_d F κ ξ d a ξ m := by
  have v : Stem_d F κ ξ d a f := ⟨p₀.1,.inr ⟨_,p₀.2⟩⟩
  exact ⟨v,p₀.2.1,_,_,v,Stem_d.last d₀,p₀.2.2⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
