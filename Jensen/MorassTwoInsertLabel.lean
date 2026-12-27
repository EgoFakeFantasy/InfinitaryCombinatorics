import MorassTwoReserve

/-! # Selecting images for the unmarked points

An anchor must go to its prescribed value. At an omitted point z take
the least possible value of g(r(z)) among all arrows reserved for the
interval containing z. No choice of a sequence of arrows is required.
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

set_predicate Filler_d / morassTwoFiller_m (D j b t f r z y) in M :=
  ⟪∃ g a, Map_d(D,j,b,g) ∧ Reserve_d(t,f,z,g) ∧
    rd_entry0_sat_l(z,a,r) ∧ rd_entry0_sat_l(a,y,g)⟫

set_predicate Inserted_d / morassTwoInserted_m (D j b t f r z y) in M :=
  ⟪(∃ x, rd_entry0_sat_l(x,z,t) ∧ rd_entry0_sat_l(x,y,f)) ∨
    (Omitted_d(t,z) ∧ Filler_d(D,j,b,t,f,r,z,y) ∧ ∀ a ∈ y, ¬ Filler_d(D,j,b,t,f,r,z,a))⟫

namespace Stretch
variable (ctx : Stretch Z D N j b u α v w t f r)
include ctx

theoremₛ act (m : Map_d D j b g) : Arrow_d v w g := by
  obtain ⟨_,c⟩ := ctx.src
  obtain ⟨_,d⟩ := ctx.dst
  exact ctx.arrow ctx.bn c d m

theoremₛ ov : M.IsOrdinal v := by
  obtain ⟨_,c⟩ := ctx.src
  exact (ctx.row (ctx.down ctx.bn ctx.leg.1) c).1

theoremₛ ow : M.IsOrdinal w := by
  obtain ⟨_,d⟩ := ctx.dst
  exact (ctx.row ctx.bn d).1

theoremₛ fill_mem (m : Filler_d D j b t f r z y) : M.mem y w := by
  obtain ⟨_,_,a,_,_,e⟩ := m
  exact ((ctx.act a).fn.bound_l e).2

theoremₛ insert_mem (m : Inserted_d D j b t f r z y) : M.mem y w := by
  rcases m with ⟨_,_,e⟩|⟨_,h,_⟩
  · exact ((ctx.act ctx.leg).fn.bound_l e).2
  exact ctx.fill_mem h

theoremₛ insert (za : M.mem z α) : ∃ y, Inserted_d D j b t f r z y := by
  by_cases anchor : ∃ x, Rd_entry_d x z t
  · obtain ⟨x,xz⟩ := anchor
    obtain ⟨_,e⟩ := (ctx.act ctx.leg).get (ctx.uv _ (ctx.data.fn.bound_l xz).1)
    exact ⟨_,.inl ⟨x,xz,e⟩⟩
  have missing : Omitted_d t z := fun x e => anchor ⟨x,e⟩
  obtain ⟨g,m,h⟩ := ctx.reserve za missing
  obtain ⟨a,e⟩ := ctx.tail.1.get za
  obtain ⟨_,d⟩ := (ctx.act m).get (ctx.tail.1.fn.bound_l e).2
  have p : Filler_d D j b t f r z _ := ⟨g,a,m,h,e,d⟩
  obtainₛ A, read := ⟪y ∈ w | Filler_d(D,j,b,t,f,r,z,y)⟫
  obtain ⟨_,u,q⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨_,(read _).mpr ⟨ctx.fill_mem p,p⟩⟩
  exact ⟨_,.inr ⟨missing,((read _).mp u).2,fun _ l p' =>
    q _ ((read _).mpr ⟨ctx.fill_mem p',p'⟩) l⟩⟩

theoremₛ insert_eq (m : Inserted_d D j b t f r z x) (n : Inserted_d D j b t f r z y) :
    x = y := by
  rcases m with ⟨_,xz,h⟩|⟨a,p,b⟩ <;> rcases n with ⟨_,yz,e⟩|⟨u,s,d⟩
  · obtain rfl := ctx.data.inj Z ctx.ou xz yz
    exact ctx.value ctx.bn ctx.leg h e
  · exact (u _ xz).elim
  · exact (a _ yz).elim
  rcases ctx.ow.compare_eq_l Z.1 (ctx.fill_mem p) (ctx.fill_mem s) with e|l|l
  · exact e
  · exact (d _ l p).elim
  exact (b _ l s).elim

end Stretch

end InfinitaryCombinatorics.Jensen.MorassTwo
