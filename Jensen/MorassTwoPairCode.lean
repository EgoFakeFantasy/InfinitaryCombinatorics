import MorassTwoSiteRecord
import MorassTwoWindowCopy

/-! # An internal pair of marked sites with one clock

The two ordinary site records have identical towers and times.
Keep the original site codes so either projection can use the
existing continuous tower construction.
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

set_predicate PairCode_d / morassTwoPairCode_m (a D U i x f z p) in M :=
  ⟪∃ r s, kpair_sat_l(a,r,s) ∧ SiteCode_d(r,D,U,i,x,f) ∧ SiteCode_d(s,D,U,i,z,p)⟫

set_predicate PairAt_d / morassTwoPairAt_m (P l D U i x f z p) in M :=
  ⟪∃ a, rd_entry0_sat_l(l,a,P) ∧ PairCode_d(a,D,U,i,x,f,z,p)⟫

theoremₛ pair_code (Z : M.Models ZF) (D U i x f z p : M.Domain) :
    ∃ a, PairCode_d a D U i x f z p := by
  obtain ⟨r,e⟩ := site_code Z D U i x f
  obtain ⟨s,d⟩ := site_code Z D U i z p
  obtain ⟨_,k⟩ := (pairs Z).total r s
  exact ⟨_,r,s,k,e,d⟩

theoremₛ SiteCode_d.eq (r : SiteCode_d a D U i x f) (s : SiteCode_d a E V j y g) :
    D = E ∧ U = V ∧ i = j ∧ x = y ∧ f = g := by
  obtain ⟨_,p,b⟩ := r
  obtain ⟨_,q,c⟩ := s
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M p q
  obtain ⟨rfl,rfl,rfl,rfl⟩ := b.eq c
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theoremₛ PairCode_d.eq (r : PairCode_d a D U i x f z p) (s : PairCode_d a E V j y g w q) :
    D = E ∧ U = V ∧ i = j ∧ x = y ∧ f = g ∧ z = w ∧ p = q := by
  obtain ⟨_,_,u,c,d⟩ := r
  obtain ⟨_,_,v,e,l⟩ := s
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M u v
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := c.eq e
  exact ⟨rfl,rfl,rfl,rfl,rfl,(d.eq l).2.2.2⟩

theoremₛ PairAt_d.eq (r : PairAt_d P l D U i x f z p) (s : PairAt_d P l E V j y g w q)
    (seq : M.IsSequenceOfLength (pairs Z) P Γ) :
    D = E ∧ U = V ∧ i = j ∧ x = y ∧ f = g ∧ z = w ∧ p = q := by
  obtain ⟨_,a,u⟩ := r
  obtain ⟨_,b,v⟩ := s
  obtain rfl := seq.2.1.2 _ _ _ a b
  exact u.eq v

theoremₛ PairAt_d.index (r : PairAt_d P l D U i x f z p)
    (seq : M.IsSequenceOfLength (pairs Z) P Γ) : M.mem l Γ := by
  obtain ⟨_,a,_⟩ := r
  exact (seq.2.2 _).mpr ⟨_,a⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
