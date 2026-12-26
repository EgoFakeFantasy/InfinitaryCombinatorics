import MorassTwoScheduledStep
import MorassTwoPointAction

/-! # Reading embedding laws on a longer lower diagram

Agreement of the lower cells through both endpoints suffices.
In particular a critical point is read using the *next* cell,
which is available because the critical index is strictly below
the endpoint.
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


structure LowerCopy (Z : M.Models ZF) (D E N : M.Domain) : Prop where
  ord : M.IsOrdinal N
  same : Copies_d N D E

namespace LowerCopy
variable (cp : LowerCopy Z D E N)
include cp

theoremₛ back : LowerCopy Z E D N := ⟨cp.ord,cp.same.back⟩

theoremₛ label (jn : M.mem j N) (h : Label_d D j x) : Label_d E j x := by
  obtain ⟨_,_,c,m⟩ := h
  exact ⟨_,_,(cp.same _ jn _ _).mpr c,m⟩

theoremₛ leg (jn : M.mem j N) (h : Leg_d D i j f) : Leg_d E i j f := cp.same.leg jn h

theoremₛ crit (an' : M.mem a N) (ja : M.mem j a)
    (crit : Critical_d D j x) : Critical_d E j x := by
  have jn := cp.ord.transitive _ an' _ ja
  obtain ⟨k,ok,s⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (cp.ord.mem jn)
  have kn := (Le_d.succ_le Z s ok (cp.ord.mem an') ja).inside cp.ord an'
  exact cp.same.critical Z jn kn s crit

theoremₛ functions (an' : M.mem a N) (bn : M.mem b N) (e : Embedding_d D a b f) :
    Functions_d E a b f := by
  refine ⟨e.fn.1,?_,?_⟩
  · intro j v x ja q lab
    obtain ⟨y,m,r,s⟩ := e.fn.point ja q (cp.back.label (ja.inside cp.ord an') lab)
    exact ⟨y,cp.label ((e.le ja q).inside cp.ord bn) m,r,s⟩
  intro j k u v g ka l r h
  obtain ⟨t',m,p,q⟩ := e.fn.image ka l r (cp.back.leg (ka.inside cp.ord an') h)
  exact ⟨t',cp.leg ((e.le ka r).inside cp.ord bn) m,p,q⟩

theoremₛ embedding (an' : M.mem a N) (bn : M.mem b N) (e : Embedding_d D a b f) :
    Embedding_d E a b f := by
  refine ⟨cp.functions an' bn e,⟨e.2.1.1,e.2.1.2.1,?_,?_⟩,?_,?_⟩
  · intro j x y u v ja l r
    have jn := ja.inside cp.ord an'
    exact e.2.1.2.2.1 _ _ _ _ _ ja (cp.back.label jn l) (cp.back.label jn r)
  · intro j v x y ja crit p q
    exact cp.crit bn (e.lt ja p) (e.2.1.2.2.2 _ _ _ _ ja (cp.back.crit an' ja crit) p q)
  · intro j k l p q r u v w la m n o
    have ln := la.inside cp.ord an'
    exact e.2.2.1 j k l p q r u v w la (cp.back.leg (cp.ord.transitive _ ln _ n.1) m)
      (cp.back.leg ln n) (cp.back.leg ln o)
  intro j k g x y t' u v ka m
  exact e.2.2.2 j k g x y t' u v ka (cp.back.leg (ka.inside cp.ord an') m)

theoremₛ vertical (an' : M.mem a N) (p : Vertical_d D a f g h) :
    Vertical_d E a f g h := by
  refine ⟨p.1,?_,?_⟩
  · intro i j x y z ia l
    exact p.2.1 i j x y z ia (cp.back.label (ia.inside cp.ord an') l)
  intro i j u v e r t' ja l
  exact p.2.2 i j u v e r t' ja (cp.back.leg (ja.inside cp.ord an') l)

theoremₛ equal (an' : M.mem a N) (p : Equal_d D a f g) : Equal_d E a f g := by
  refine ⟨p.1,?_,?_⟩
  · intro i x y ia l
    exact p.2.1 i x y ia (cp.back.label (ia.inside cp.ord an') l)
  intro i j e r ja l
  exact p.2.2 i j e r ja (cp.back.leg (ja.inside cp.ord an') l)

theoremₛ fixed (an' : M.mem a N) (p : FixedBelow_d D a m) : FixedBelow_d E a m := by
  refine ⟨p.1,?_,?_⟩
  · intro j ja x l
    exact p.2.1 _ ja x (cp.back.label (cp.ord.transitive _ an' _ ja) l)
  intro j ja i e l
  exact p.2.2 _ ja i e (cp.back.leg (cp.ord.transitive _ an' _ ja) l)

theoremₛ first (an' : M.mem a N) (p : First_d D a t m) : First_d E a t m :=
  fun _ _ lab => p _ _ (cp.back.label an' lab)

theoremₛ left (an' : M.mem a N) (bn : M.mem b N) (p : Left_d D a b t m) : Left_d E a b t m :=
  ⟨cp.leg bn p.1,cp.fixed an' p.2.1,cp.first an' p.2.2⟩

theoremₛ right (an' : M.mem a N) (bn : M.mem b N) (e : Embedding_d D a b m)
    (p : Right_d D a b i m) : Right_d E a b i m := by
  obtain ⟨ia,fix,tail,⟨r,h,k'⟩,full⟩ := p
  have in' := cp.ord.transitive _ an' _ ia
  refine ⟨ia,cp.fixed in' fix,tail,⟨r,cp.leg an' h,cp.first in' k'⟩,?_⟩
  intro j k u v t' ij jk ka l q n
  obtain ⟨f,h',m'⟩ := full j k u v t' ij jk ka l q (cp.back.leg ((e.le ka q).inside cp.ord bn) n)
  exact ⟨f,cp.leg (ka.inside cp.ord an') h',m'⟩

end LowerCopy

end InfinitaryCombinatorics.Jensen.MorassTwo
