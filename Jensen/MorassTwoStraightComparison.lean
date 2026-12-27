import MorassTwoGrowFork

/-! # An internal registry for the comparison maps

Filter each horizontal registry to just the maps comparing the
designated entrances. No choice is used in the filtering. Off-domain
entries in the original registries cannot introduce spurious maps.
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

set_predicate Comparing_d / morassTwoComparing_m (D i X Q a b f) in M :=
  ⟪∃ s t, rd_entry0_sat_l(a,s,Q) ∧ rd_entry0_sat_l(b,t,Q) ∧ GrowingMap_d(D,i,X,a,b,s,t,f)⟫

set_predicate ComparisonRow_d / morassTwoComparisonRow_m (D i X Q b w B) in M :=
  ⟪∃ A, Cell_d(D,b,w,A) ∧ ∀ p, p ∈ B ↔
    (p ∈ A ∧ ∃ a f, kpair_sat_l(p,a,f) ∧ Comparing_d(D,i,X,Q,a,b,f))⟫

theoremₛ ComparisonRow_d.eq (row : ComparisonRow_d D i X Q b w B) (st : Stage Z D θ)
    (bt : M.mem b θ) (row' : ComparisonRow_d D i X Q b v A) : w = v ∧ B = A := by
  obtain ⟨_,p,u⟩ := row
  obtain ⟨_,q,t⟩ := row'
  obtain ⟨rfl,rfl⟩ := st.diag.1.eq bt p q
  exact ⟨rfl,Z.1.eq_of_same_members _ _ fun x => (u x).trans (t x).symm⟩

theoremₛ comparison_table (st : Stage Z D θ) (i X Q : M.Domain) :
    ∃ R, ∀ a b f, M.mem b θ → (Map_d R a b f ↔ Comparing_d D i X Q a b f) := by
  let I := pairs Z
  obtainₛ Y, _range, R, fn, read := ⟪b ∈ θ ↦ z | ∃ w B,
    kpair_sat_l(z,w,B) ∧ ComparisonRow_d(D,i,X,Q,b,w,B)⟫ using I
  case total =>
    intro b bt
    obtain ⟨w,A,c⟩ := st.cell bt
    obtainₛ B, cut := ⟪p ∈ A | ∃ a f, kpair_sat_l(p,a,f) ∧ Comparing_d(D,i,X,Q,a,b,f)⟫
    obtain ⟨z,e⟩ := I.total w B
    exact ⟨z,w,B,e,A,c,cut⟩
  case unique =>
    rintro b bt _ _ ⟨_,_,k,u⟩ ⟨_,_,l,v⟩
    obtain ⟨rfl,rfl⟩ := u.eq st bt v
    exact kpair_unique_l M Z.1 k l
  refine ⟨R,?_⟩
  intro a b f bt
  constructor
  · rintro ⟨_,_,_,⟨_,e,k⟩,⟨_,l,m⟩⟩
    obtain ⟨_,_,_,u,_,_,v⟩ := (read _ _).mp e
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k u
    obtain ⟨_,_,_,p,d⟩ := (v _).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M l p
    exact d
  intro h
  obtain ⟨_,_,e⟩ := fn.2.2 _ bt
  obtain ⟨_,w,B,k,_,c,v⟩ := (read _ _).mp e
  obtain ⟨_,_,_,_,g⟩ := id h
  have map := (growingMap_iff.mp g).leg
  obtain ⟨p,l,m⟩ := st.entry bt c map
  exact ⟨map.1,w,B,⟨_,e,k⟩,p,l,(v _).mpr ⟨m,a,f,l,h⟩⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
