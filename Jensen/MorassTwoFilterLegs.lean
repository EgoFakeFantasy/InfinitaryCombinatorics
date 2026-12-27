import MorassTwoSingleProduct

/-! # Selecting legs of an ordinary diagram

Shared set-theoretic bookkeeping for two internal selections.
Separation and replacement are applied at the individual defining
formula, so no comprehension for external predicates is used.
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

theoremₛ selected_row (st : Stage Z V H) (jh : M.mem j H) (cj : Cell_d V j b C)
    (pick : M.Domain → M.Domain → Prop) (leg : ∀ i f, pick i f → Map_d V i j f)
    (read : ∀ t, M.mem t A ↔ M.mem t C ∧ ∃ i f, KPair_d M t i f ∧ pick i f) :
    ∀ t, M.mem t A ↔ ∃ i f, KPair_d M t i f ∧ pick i f := by
  intro t
  refine (read _).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨_,_,q,m⟩ := h
  obtain ⟨_,q',l⟩ := st.entry jh cj (leg _ _ m)
  exact kpair_unique_l M Z.1 q' q ▸ l

theoremₛ selected_legs (Z : M.Models ZF) (pick : M.Domain → M.Domain → M.Domain → Prop)
    (lt : ∀ i j f, pick i j f → M.mem i j)
    (total : ∀ j, M.mem j H → ∃ z, Rd_entry_d j z R)
    (graph : ∀ j z, Rd_entry_d j z R → ∃ A, KPair_d M z A A ∧
      ∀ t, M.mem t A ↔ ∃ i f, KPair_d M t i f ∧ pick i j f) :
    ∀ j, M.mem j H → ∀ i f, Map_d R i j f ↔ pick i j f := by
  intro j jh i f
  constructor
  · rintro ⟨_,_,_,⟨_,a,b⟩,t,k,l⟩
    obtain ⟨_,c,r⟩ := graph _ _ a
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M b c
    obtain ⟨_,_,k',p⟩ := (r t).mp l
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k k'
    exact p
  intro p
  obtain ⟨_,a⟩ := total _ jh
  obtain ⟨A,c,r⟩ := graph _ _ a
  obtain ⟨t,k⟩ := (pairs Z).total i f
  exact ⟨lt _ _ _ p,A,A,⟨_,a,c⟩,t,k,(r t).mpr ⟨i,f,k,p⟩⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
