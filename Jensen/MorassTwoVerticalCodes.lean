import MorassTwoVerticalMarks

/-! # Coding the labels at their upper indices

Each local index names both a point of the row and a position in the
common label order. Construct the internal relation of these pairs
at every stage in J using separation.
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

set_predicate VerticalCodes_d / morassTwoVerticalCodes_m (P A G) in M :=
  ⟪∀ i x σ f b, MarkSite_d(P,A,i,x,σ,f,b) → ∀ z u, Cell_d(G,i,z,u) ↔
    ∃ d, rd_entry0_sat_l(d,z,b) ∧ rd_entry0_sat_l(d,u,f)⟫

theoremₛ VerticalMarks_d.codes (h : VerticalMarks_d D U J P A δ)
    (Z : M.Models ZF) (p₀ : Arrow_d J N P) : ∃ G, VerticalCodes_d P A G := by
  let I := pairs Z
  obtain ⟨W,bound⟩ := path_bound Z D
  obtainₛ Y, pair := ⟪δ × W⟫ using I
  obtainₛ X, box := ⟪J × Y⟫ using I
  obtainₛ G, read := ⟪t ∈ X | ∃ i x σ f b d z u r,
    MarkSite_d(P,A,i,x,σ,f,b) ∧ rd_entry0_sat_l(d,z,b) ∧ rd_entry0_sat_l(d,u,f) ∧
    kpair_sat_l(r,z,u) ∧ kpair_sat_l(t,i,r)⟫
  refine ⟨G,?_⟩
  intro i x σ f b p z u
  constructor
  · rintro ⟨_,⟨_,k,m⟩,l⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,q,d,e,r,s⟩ := (read _).mp m
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M k s
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M l r
    obtain ⟨_,_,rfl,rfl⟩ := MarkSite_d.unique p₀ h.2.1 p q
    exact ⟨_,d,e⟩
  rintro ⟨d,a,e⟩
  obtain ⟨_,⟨_,_,c,af⟩,ab⟩ := h.data p
  obtain ⟨r,k⟩ := I.total z u
  obtain ⟨t,l⟩ := I.total i r
  have uw := bound _ _ (show Pt_d D x u from ⟨_,_,c,(af.fn.bound_l e).2⟩)
  have ry := (pair _).mpr ⟨z,(ab.fn.bound_l a).2,u,uw,k⟩
  have tx := (box _).mpr ⟨i,(p₀.fn.bound_l p.1).1,r,ry,l⟩
  exact ⟨r,⟨t,l,(read _).mpr ⟨tx,i,x,σ,f,b,d,z,u,r,p,a,e,k,l⟩⟩,k⟩

theoremₛ VerticalMarks_d.code (h : VerticalMarks_d D U J P A δ)
    (codes : VerticalCodes_d P A G) (site : MarkSite_d P A i x σ f b)
    (du : Rd_entry_d d u f) : ∃ l, Cell_d G i l u := by
  obtain ⟨_,⟨_,_,_,af⟩,ab⟩ := h.data site
  obtain ⟨_,dz⟩ := ab.get (af.fn.bound_l du).1
  exact ⟨_,(codes _ _ _ _ _ site _ _).mpr ⟨_,dz,du⟩⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
