import MorassTwoTailTriangles

/-! # Directedness at a new limit row

For an arrow from before the junction, factor it at the junction
first. Lift one common last factor for both tails and only then
compose the old initial factors back in.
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

theoremₛ common_tail (q : Rd_entry_d k y τ) (lim : M.IsLimitOrdinal k)
    (xy : M.mem x y) (n : ¬ M.mem x a) (f' : Map_d E x y f) (g' : Map_d E x y g) :
    ∃ z, M.mem x z ∧ M.mem z y ∧ ∃ h p r, Map_d E z y h ∧
      Map_d E x z p ∧ Map_d E x z r ∧ Product_d p h f ∧ Product_d r h g := by
  obtain ⟨j,ij,jk,l⟩ := ctx.idx.invert q xy n
  have kh := (ctx.idx.map.fn.bound_l q).1
  obtain ⟨u,ju,uk,h,p,r,t',s,v,m,m'⟩ := ctx.directed kh lim jk
    ((ctx.full ij jk l q).mp f') ((ctx.full ij jk l q).mp g')
  obtain ⟨z,w⟩ := ctx.idx.get (.inr ((ctx.idx.ja q).below ctx.idx.oa uk))
  have iu : Le_d i u := .inr (ij.inside (lim.1.mem uk) ju)
  exact ⟨z,(ctx.idx.map.strict l w).mp ju,(ctx.idx.map.strict w q).mp uk,h,p,r,
    (ctx.full iu uk w q).mpr t',(ctx.full ij ju l w).mpr s,(ctx.full ij ju l w).mpr v,m,m'⟩

theoremₛ common (ik : M.mem i k) (q : Rd_entry_d k y τ) (lim : M.IsLimitOrdinal y)
    (xy : M.mem x y) (f' : Map_d E x y f) (g' : Map_d E x y g) :
    ∃ z, M.mem x z ∧ M.mem z y ∧ ∃ h p r, Map_d E z y h ∧
      Map_d E x z p ∧ Map_d E x z r ∧ Product_d p h f ∧ Product_d r h g := by
  have lk := ctx.idx.limit q ik lim
  by_cases xa : M.mem x a
  · obtain ⟨_,_,u,v,t'⟩ := ctx.factor_at ik q xa f'
    obtain ⟨_,_,u',v',s'⟩ := ctx.factor_at ik q xa g'
    obtain ⟨z,az,zy,h,_,_,e,p,r,m,m'⟩ :=
      ctx.common_tail q lk v.1 (KP.mem_irrefl_d (ZF.modelsKP Z) _) v v'
    obtain ⟨l,_,_,w⟩ := ctx.idx.invert q zy
      (fun za => KP.mem_irrefl_d (ZF.modelsKP Z) _ (ctx.idx.oa.transitive _ za _ az))
    have il := (ctx.idx.map.strict ctx.idx.start w).mpr az
    have zk := (ctx.idx.map.fn.bound_l w).2
    obtain ⟨p',d,prd⟩ := ctx.compose_at il w u p
    obtain ⟨r',c,prc⟩ := ctx.compose_at il w u' r
    exact ⟨z,d.1,zy,h,p',r',e,d,c,ctx.left_assoc zk u p d prd m t',
      ctx.left_assoc zk u' r c prc m' s'⟩
  exact ctx.common_tail q lk xy xa f' g'

theoremₛ join_row (ik : M.mem i k) (q : Rd_entry_d k y τ) (lim : M.IsLimitOrdinal y)
    (cy : Cell_d E y w B) (xy : M.mem x y) (f' : Rd_entry_d x f B) (g' : Rd_entry_d x g B) :
    Morass.Join_d E x y B f g := by
  have yk := (ctx.idx.map.fn.bound_l q).2
  obtain ⟨z,xz,zy,h,p,r,e,l,n,m,m'⟩ := ctx.common ik q lim xy
    ((ctx.lookup yk cy xy).mp f') ((ctx.lookup yk cy xy).mp g')
  have zk := ctx.idx.big.transitive _ yk _ zy
  obtain ⟨_,_,cz⟩ := ctx.table.cell zk
  exact ⟨z,zy,xz,_,_,h,p,r,cz,(ctx.lookup yk cy zy).mpr e,
    (ctx.lookup zk cz xz).mpr l,(ctx.lookup zk cz xz).mpr n,m,m'⟩

end TailTable

end InfinitaryCombinatorics.Jensen.MorassTwo
