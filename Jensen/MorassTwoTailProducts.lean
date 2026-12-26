import MorassTwoTailRead

/-! # Composing and splitting arrows across the junction

First handle the three regions separately, then use associativity
of the very same arrow graphs. No induction on an external sequence
of rows is needed.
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


theoremₛ product_left_assoc (ab : Product_d a b c) (bd : Product_d b d f)
    (af : Product_d a f e) (ha : Fn0_d u v a) (hb : Fn0_d v w b)
    (hc : Fn0_d u w c) : Product_d c d e := by
  intro x y z xy yz
  obtain ⟨_,l,m⟩ := ab.middle ha hb hc xy
  exact af _ _ _ l (bd _ _ _ m yz)

namespace TailTable
variable (ctx : TailTable Z κ D H K i a t V b τ E)
include ctx

theoremₛ arrow (yk : M.mem y K) (cx : Cell_d E x u A) (cy : Cell_d E y w B)
    (p : Map_d E x y f) : Arrow_d u w f := by
  rcases ctx.idx.cases yk with yh|⟨k,ik,q⟩
  · exact ctx.ins.arrow yh ((ctx.copy _ (ctx.ins.down yh p.1) _ _).mp cx)
      ((ctx.copy _ yh _ _).mp cy) (ctx.copy.back.leg yh p)
  obtain ⟨_,s⟩ := ctx.decode (.inr ik) q cy
  by_cases xa : M.mem x a
  · exact ctx.old_arrow ((ctx.bridge xa ik q).mp p) ((ctx.copy _ (ctx.old xa) _ _).mp cx) s
  obtain ⟨_,ij,jk,l⟩ := ctx.idx.invert q p.1 xa
  obtain ⟨_,r⟩ := ctx.decode ij l cx
  exact ((ctx.full ij jk l q).mp p).arrow Z r s

theoremₛ right_assoc (yk : M.mem y K) (m : Map_d E x z f) (n : Map_d E z y g)
    (l : Map_d E x y h) (ab : Product_d p f q) (cd : Product_d q g r)
    (bd : Product_d f g h) : Product_d p h r := by
  have zk := ctx.idx.big.transitive _ yk _ n.1
  obtain ⟨_,_,cx⟩ := ctx.table.cell (ctx.idx.big.transitive _ yk _ l.1)
  obtain ⟨_,_,cy⟩ := ctx.table.cell yk
  obtain ⟨_,_,cz⟩ := ctx.table.cell zk
  exact ab.right_assoc cd bd (ctx.arrow zk cx cz m).fn (ctx.arrow yk cz cy n).fn
    (ctx.arrow yk cx cy l).fn

theoremₛ left_assoc (yk : M.mem y K) (m : Map_d E x z f) (n : Map_d E z y g)
    (l : Map_d E x y h) (ab : Product_d f g h) (bd : Product_d g p q)
    (af : Product_d f q r) : Product_d h p r := by
  have zk := ctx.idx.big.transitive _ yk _ n.1
  obtain ⟨_,_,cx⟩ := ctx.table.cell (ctx.idx.big.transitive _ yk _ l.1)
  obtain ⟨_,_,cy⟩ := ctx.table.cell yk
  obtain ⟨_,_,cz⟩ := ctx.table.cell zk
  exact product_left_assoc ab bd af (ctx.arrow zk cx cz m).fn (ctx.arrow yk cz cy n).fn
    (ctx.arrow yk cx cy l).fn

theoremₛ compose_old (yh : M.mem y H) (p : Map_d E x z f) (q : Map_d E z y g) :
    ∃ h, Map_d E x y h ∧ Product_d f g h := by
  obtain ⟨h,l,r⟩ := ctx.ins.compose yh (ctx.copy.back.leg (ctx.ins.down yh q.1) p)
    (ctx.copy.back.leg yh q)
  exact ⟨h,ctx.copy.leg yh l,r⟩

theoremₛ factor_old (yh : M.mem y H) (xz : M.mem x z) (zy : M.mem z y)
    (m : Map_d E x y h) : ∃ f g, Map_d E x z f ∧ Map_d E z y g ∧ Product_d f g h := by
  obtain ⟨f,g,p,q,r⟩ := ctx.ins.factor yh xz zy (ctx.copy.back.leg yh m)
  exact ⟨f,g,ctx.copy.leg (ctx.ins.down yh zy) p,ctx.copy.leg yh q,r⟩

theoremₛ compose_at (ik : M.mem i k) (q : Rd_entry_d k y τ)
    (m : Map_d E x a f) (n : Map_d E a y g) :
    ∃ h, Map_d E x y h ∧ Product_d f g h := by
  obtain ⟨h,t',r⟩ := ctx.cross (ctx.idx.map.fn.bound_l q).1
    (ctx.copy.back.leg ctx.ins.last m) ((ctx.full (.inl rfl) ik ctx.idx.start q).mp n)
  exact ⟨h,(ctx.bridge m.1 ik q).mpr t',r⟩

theoremₛ factor_at (ik : M.mem i k) (q : Rd_entry_d k y τ) (xa : M.mem x a)
    (m : Map_d E x y h) : ∃ f g, Map_d E x a f ∧ Map_d E a y g ∧ Product_d f g h := by
  obtain ⟨f,g,_,_,_,_,l,p,_,_,_,r⟩ := (ctx.bridge xa ik q).mp m
  exact ⟨f,g,ctx.copy.leg ctx.ins.last l,(ctx.full (.inl rfl) ik ctx.idx.start q).mpr p,r⟩

theoremₛ compose_new (q : Rd_entry_d k y τ) (nx : ¬ M.mem x a)
    (m : Map_d E x z f) (n : Map_d E z y g) :
    ∃ h, Map_d E x y h ∧ Product_d f g h := by
  have nz : ¬ M.mem z a := fun za => nx (ctx.idx.oa.transitive _ za _ m.1)
  obtain ⟨l,il,lk,lz⟩ := ctx.idx.invert q n.1 nz
  obtain ⟨j,ij,jl,jx⟩ := ctx.idx.invert lz m.1 nx
  have kh := (ctx.idx.map.fn.bound_l q).1
  have jk := ctx.ins.earlier kh lk jl
  obtain ⟨h,p,r⟩ := ctx.compose kh ((ctx.full ij jl jx lz).mp m) ((ctx.full il lk lz q).mp n)
  exact ⟨h,(ctx.full ij jk jx q).mpr p,r⟩

theoremₛ factor_new (q : Rd_entry_d k y τ) (nx : ¬ M.mem x a)
    (xz : M.mem x z) (zy : M.mem z y) (m : Map_d E x y h) :
    ∃ f g, Map_d E x z f ∧ Map_d E z y g ∧ Product_d f g h := by
  have nz : ¬ M.mem z a := fun za => nx (ctx.idx.oa.transitive _ za _ xz)
  obtain ⟨l,il,lk,lz⟩ := ctx.idx.invert q zy nz
  obtain ⟨j,ij,jl,jx⟩ := ctx.idx.invert lz xz nx
  have kh := (ctx.idx.map.fn.bound_l q).1
  have jk := ctx.ins.earlier kh lk jl
  obtain ⟨f,g,p,r,s⟩ := ctx.factor kh jl lk ((ctx.full ij jk jx q).mp m)
  exact ⟨f,g,(ctx.full ij jl jx lz).mpr p,(ctx.full il lk lz q).mpr r,s⟩

end TailTable

end InfinitaryCombinatorics.Jensen.MorassTwo
