import MorassTwoTailProducts

/-! # The complete triangle law on new target rows

Split the middle index at a. For a middle row above a the
two old factors are regrouped on the other side of the junction.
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


namespace TailTable
variable (ctx : TailTable Z κ D H K i a t V b τ E)
include ctx

theoremₛ ab_mem : M.mem a K := ctx.idx.big.transitive _ ctx.idx.right.predecessor_mem _ ctx.idx.ab

theoremₛ multiply (ik : M.mem i k) (q : Rd_entry_d k y τ)
    (m : Map_d E x z f) (n : Map_d E z y g) :
    ∃ h, Map_d E x y h ∧ Product_d f g h := by
  have yk := (ctx.idx.map.fn.bound_l q).2
  have oy := ctx.idx.big.mem yk
  have ay := (ctx.idx.map.strict ctx.idx.start q).mp ik
  rcases oy.compare_eq_l Z.1 n.1 ay with rfl|za|az
  · exact ctx.compose_at ik q m n
  · obtain ⟨p,r,l,e,d⟩ := ctx.factor_at ik q za n
    obtain ⟨s,v,w⟩ := ctx.compose_old ctx.ins.last m l
    obtain ⟨h,a',b'⟩ := ctx.compose_at ik q v e
    exact ⟨h,a',ctx.right_assoc yk l e n w b' d⟩
  by_cases xa : M.mem x a
  · obtain ⟨l,_,_,lz⟩ := ctx.idx.invert q n.1
      (fun za => KP.mem_irrefl_d (ZF.modelsKP Z) _ (ctx.idx.oa.transitive _ za _ az))
    have il' := (ctx.idx.map.strict ctx.idx.start lz).mpr az
    obtain ⟨p,r,u,v,w⟩ := ctx.factor_at il' lz xa m
    obtain ⟨h,h',e⟩ := ctx.compose_new q (KP.mem_irrefl_d (ZF.modelsKP Z) a) v n
    obtain ⟨s,s',d⟩ := ctx.compose_at ik q u h'
    exact ⟨s,s',ctx.left_assoc (ctx.idx.map.fn.bound_l lz).2 u v m w e d⟩
  exact ctx.compose_new q xa m n

theoremₛ divide (ik : M.mem i k) (q : Rd_entry_d k y τ)
    (xz : M.mem x z) (zy : M.mem z y) (m : Map_d E x y h) :
    ∃ f g, Map_d E x z f ∧ Map_d E z y g ∧ Product_d f g h := by
  have yk := (ctx.idx.map.fn.bound_l q).2
  have oy := ctx.idx.big.mem yk
  have ay := (ctx.idx.map.strict ctx.idx.start q).mp ik
  rcases oy.compare_eq_l Z.1 zy ay with rfl|za|az
  · exact ctx.factor_at ik q xz m
  · obtain ⟨p,r,l,e,d⟩ := ctx.factor_at ik q (ctx.idx.oa.transitive _ za _ xz) m
    obtain ⟨f,g,u,v,w⟩ := ctx.factor_old ctx.ins.last xz za l
    obtain ⟨s,n,t'⟩ := ctx.compose_at ik q v e
    exact ⟨f,s,u,n,ctx.right_assoc yk v e n w d t'⟩
  by_cases xa : M.mem x a
  · obtain ⟨l,_,_,lz⟩ := ctx.idx.invert q zy
      (fun za => KP.mem_irrefl_d (ZF.modelsKP Z) _ (ctx.idx.oa.transitive _ za _ az))
    have il := (ctx.idx.map.strict ctx.idx.start lz).mpr az
    obtain ⟨p,r,u,v,w⟩ := ctx.factor_at ik q xa m
    obtain ⟨f,g,u',v',e⟩ := ctx.factor_new q (KP.mem_irrefl_d (ZF.modelsKP Z) a) az zy v
    obtain ⟨s,n,d⟩ := ctx.compose_at il lz u u'
    exact ⟨s,g,n,v',ctx.left_assoc (ctx.idx.map.fn.bound_l lz).2 u u' n d e w⟩
  exact ctx.factor_new q xa xz zy m

theoremₛ triangle (ik : M.mem i k) (q : Rd_entry_d k y τ)
    (cy : Cell_d E y w B) (cz : Cell_d E z v A) (xz : M.mem x z) (zy : M.mem z y) :
    Triangle_d x z A B := by
  have yk := (ctx.idx.map.fn.bound_l q).2
  have zk := ctx.idx.big.transitive _ yk _ zy
  have xy := (ctx.idx.big.mem yk).transitive _ zy _ xz
  constructor
  · intro f g l r
    obtain ⟨h,n,t'⟩ := ctx.multiply ik q ((ctx.lookup zk cz xz).mp l) ((ctx.lookup yk cy zy).mp r)
    exact ⟨h,(ctx.lookup yk cy xy).mpr n,t'⟩
  intro h t'
  obtain ⟨f,g,p,r,s⟩ := ctx.divide ik q xz zy ((ctx.lookup yk cy xy).mp t')
  exact ⟨f,g,(ctx.lookup zk cz xz).mpr p,(ctx.lookup yk cy zy).mpr r,s⟩

end TailTable

end InfinitaryCombinatorics.Jensen.MorassTwo
