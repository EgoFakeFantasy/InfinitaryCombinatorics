import MorassGuide

/-! # Pointed prefixes of paths

A lower path is below an upper path from i on when a single map
carries both coordinates to each later row. Merely requiring eventual
pointwise inequality would lose the maps on the direct limit.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate Ray_d / ray_m (D p q i x a) in M :=
  ⟪rd_entry0_sat_l(i,x,p) ∧ rd_entry0_sat_l(i,a,q) ∧ x ∈ a ∧
    ∀ j y b, i ∈ j → rd_entry0_sat_l(j,y,p) → rd_entry0_sat_l(j,b,q) →
      Rect_d(D,i,x,a,j,y,b)⟫

set_predicate Below_d / pathBelow_m (D p q) in M :=
  ⟪∃ i x a, Ray_d(D,p,q,i,x,a)⟫

theoremₛ Ray_d.lt (r : Ray_d D p q i x a) : M.mem x a := r.2.2.1

theoremₛ Ray_d.below (r : Ray_d D p q i x a) : Below_d D p q := ⟨i,x,a,r⟩

theoremₛ Ray_d.lift (r : Ray_d D p q i x a) (ctx : Stage Z D h)
    (jh : M.mem j h) (ij : M.mem i j) (y' : Rd_entry_d j y p)
    (b' : Rd_entry_d j b q) (m : Map_d D i j f) (ab : Rd_entry_d a b f) :
    Rd_entry_d x y f := ctx.match_at jh (r.2.2.2 _ _ _ ij y' b') r.lt m ab

theoremₛ Ray_d.later (r : Ray_d D p q i x a) (ctx : Stage Z D h)
    (hp : Path_d D h p) (hq : Path_d D h q)
    (ij : M.mem i j) (jy : Rd_entry_d j y p) (jb : Rd_entry_d j b q) :
    Ray_d D p q j y b := by
  have jh := hp.idx jy
  have prefixMap := r.2.2.2 _ _ _ ij jy jb
  refine ⟨jy,jb,(ctx.rect_le jh prefixMap).mp r.lt,?_⟩
  intro k z c jk kz kc
  have kh := hq.idx kc
  have ik := ctx.earlier kh jk ij
  obtain ⟨y',b',_,last⟩ := ctx.rect_chain kh ij jk (r.2.2.2 _ _ _ ik kz kc)
  obtain rfl := ctx.uniq kh last.left (hp.edge jk jy kz)
  obtain rfl := ctx.uniq kh last.right (hq.edge jk jb kc)
  exact last

theoremₛ Ray_d.chain (r : Ray_d D p q i x y) (s : Ray_d D q t i y z)
    (ctx : Stage Z D h) (hq : Path_d D h q) (ht : Path_d D h t) :
    Ray_d D p t i x z := by
  obtain ⟨_,_,c,m⟩ := ht.point s.2.1
  have o := ((ctx.row (ht.idx s.2.1) c).1.mem m)
  refine ⟨r.1,s.2.1,o.transitive _ s.lt _ r.lt,?_⟩
  intro j a b ij ja jb
  have jh := ht.idx jb
  obtain ⟨l,jl⟩ := hq.get jh
  obtain ⟨_,mf,yl,zb⟩ := s.2.2.2 _ _ _ ij jl jb
  exact ⟨_,mf,r.lift ctx jh ij ja jl mf yl,zb⟩

theoremₛ Ray_d.restrict (r : Ray_d D p t i x z) (s : Ray_d D q t i y z)
    (ctx : Stage Z D h) (hq : Path_d D h q) (ht : Path_d D h t)
    (xy : M.mem x y) : Ray_d D p q i x y := by
  refine ⟨r.1,s.1,xy,?_⟩
  intro j a b ij ja jb
  have jh := hq.idx jb
  obtain ⟨c,jc⟩ := ht.get jh
  obtain ⟨_,mf,xa,zc⟩ := r.2.2.2 _ _ _ ij ja jc
  exact ⟨_,mf,xa,s.lift ctx jh ij jb jc mf zc⟩

theoremₛ Ray_d.unique (r : Ray_d D p t i x z) (s : Ray_d D q t i x z)
    (ctx : Stage Z D h) (lim : M.IsLimitOrdinal h)
    (hp : Path_d D h p) (hq : Path_d D h q) (ht : Path_d D h t) : p = q := by
  apply hp.final ctx hq
  intro j jh
  obtain ⟨k,kh,ik,jk⟩ := higher Z lim (hp.idx r.1) jh
  obtain ⟨a,ka⟩ := hp.get kh
  obtain ⟨b,kb⟩ := hq.get kh
  obtain ⟨c,kc⟩ := ht.get kh
  obtain ⟨_,mf,xa,zc⟩ := r.2.2.2 _ _ _ ik ka kc
  have xb := s.lift ctx kh ik kb kc mf zc
  exact ⟨k,jk,a,ka,(ctx.value kh mf xb xa) ▸ kb⟩

theoremₛ Path_d.ne (hp : Path_d D h p) (r : Below_d D p q) (Z : M.Models ZF) :
    p ≠ q := by
  rintro rfl
  obtain ⟨_,x,y,m⟩ := r
  obtain rfl := hp.eq m.1 m.2.1
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _ m.lt

end InfinitaryCombinatorics.Jensen.Morass
