import MorassLongChain

/-! # Straightening through a composite

For a point x and its image z, straightening fills precisely the
intervals from z up to other points in the range. This property is
preserved by composition.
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

theoremₛ Product_d.middle (r : Product_d f g t) (a : Fn0_d u v f)
    (b : Fn0_d v w g) (c : Fn0_d u w t) (xz : Rd_entry_d x z t) :
    ∃ y, Rd_entry_d x y f ∧ Rd_entry_d y z g := by
  obtain ⟨y,yv,xy⟩ := a.2.1 x (c.bound_l xz).1
  obtain ⟨_,_,e⟩ := b.2.1 _ yv
  exact ⟨y,xy,Transitions.value_unique c (r _ _ _ xy e) xz ▸ e⟩

theoremₛ Product_d.arrow (r : Product_d f g t) (a : Arrow_d u v f)
    (b : Arrow_d v w g) (c : Fn0_d u w t) : Arrow_d u w t := by
  refine ⟨c,?_⟩
  intro x y z l xz yl
  obtain ⟨_,m,n⟩ := r.middle a.fn b.fn c xz
  obtain ⟨_,p,q⟩ := r.middle a.fn b.fn c yl
  exact (a.strict m p).trans (b.strict n q)

theoremₛ Straight_d.comp (s : Straight_d f y) (t' : Straight_d g z)
    (a : Fn0_d u v f) (b : Arrow_d v w g) (c : Fn0_d u w t)
    (r : Product_d f g t) (yz : Rd_entry_d y z g) : Straight_d t z := by
  intro l d e ld ze ed
  obtain ⟨_,lk,kd⟩ := r.middle a b.fn c ld
  obtain ⟨m,me⟩ := t' _ _ _ kd ze ed
  obtain ⟨n,nm⟩ := s _ _ _ lk
    ((b.strict yz me).mpr ze) ((b.strict me kd).mpr ed)
  exact ⟨n,r _ _ _ nm me⟩

theoremₛ Fixed_d.straight (a : Arrow_d u w f) (s : Fixed_d u f)
    (o : M.IsOrdinal u) (x : M.Domain) : Straight_d f x := by
  intro t b y tb _ yb
  have tu := (a.fn.bound_l tb).1
  obtain rfl := a.eq (s t tu) tb
  exact ⟨y,s y (o.transitive _ tu _ yb)⟩

theoremₛ Product_d.right_assoc (ab : Product_d a b c) (cd : Product_d c d e)
    (bd : Product_d b d f) (hb : Fn0_d v w b) (hd : Fn0_d w u d)
    (hf : Fn0_d v u f) : Product_d a f e := by
  intro x y z xy yz
  obtain ⟨_,l,m⟩ := bd.middle hb hd hf yz
  exact cd _ _ _ (ab _ _ _ xy l) m

end InfinitaryCombinatorics.Jensen.Morass
