import MorassTwoCapStep

/-! # Refining an ordinary map to see two labels

At a limit row use directedness to carry one more label into the
range of the final map. Repeat once. Both labels are now visible
through a single final map, even if one is the formal last point.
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

def SeesCap (M : Structure.{u}) (a b f t : M.Domain) : Prop :=
  ∃ x, CapValue_d (M := M) a f b x t

theoremₛ SeesCap.pull (sees : SeesCap M a c h t) (p : Product_d f g h)
    (af : Arrow_d a b f) (ag : Arrow_d b c g) (ah : Arrow_d a c h) :
    SeesCap M b c g t := by
  obtain ⟨x,e|⟨_,rfl⟩⟩ := sees
  · obtain ⟨_,_,r⟩ := p.middle af.fn ag.fn ah.fn e
    exact ⟨_,.inl r⟩
  exact ⟨_,.top⟩

theoremₛ Cap_d.pull (cap : Cap_d a c h w) (Z : M.Models ZF)
    (ob : M.IsOrdinal b) (oc : M.IsOrdinal c)
    (af : Arrow_d a b f) (ag : Arrow_d b c g) (p : Product_d f g h)
    (e : CapValue_d b g c t w) : Cap_d a b f t := by
  have u := full_cap ag
  refine ⟨af,u.input e,?_⟩
  intro x y xy
  obtain ⟨_,yz⟩ := ag.get (af.fn.bound_l xy).2
  exact u.reflect Z ob oc (.inl yz) e (cap.2.2 _ _ (p _ _ _ xy yz))

theoremₛ cap_refine (st : Stage Z V H) (lh : M.mem l H)
    (p : Map_d V i j f) (q : Map_d V j l g) (left : Product_d f h m)
    (right : Product_d g r h) : ∃ d, Map_d V i l d ∧ Product_d d r m := by
  obtain ⟨_,l₀,s⟩ := st.compose lh p q
  refine ⟨_,l₀,?_⟩
  intro x y z xy yz
  obtain ⟨_,u,v⟩ := st.mid lh p q l₀ s xy
  exact left _ _ _ u (right _ _ _ v yz)

structure CapLimit (Z : M.Models ZF) (V H k c C : M.Domain) : Prop where
  st : Stage Z V H
  kh : M.mem k H
  lim : M.IsLimitOrdinal k
  cell : Cell_d V k c C

namespace CapLimit
variable (top₀ : CapLimit Z V H k c C)
include top₀

theoremₛ oc : M.IsOrdinal c := (top₀.st.row top₀.kh top₀.cell).1

theoremₛ seen (ik : M.mem i k) (_ci : Cell_d V i a A) (tc : Le_d t c) :
    ∃ f, Map_d V i k f ∧ SeesCap M a c f t := by
  rcases tc with rfl|tc
  · obtain ⟨_,yc⟩ := (top₀.st.row top₀.kh top₀.cell).2.1
    obtain ⟨_,_,p,_⟩ := top₀.st.reaches top₀.kh _ ik _ ⟨_,_,top₀.cell,yc⟩
    exact ⟨_,p,_,.top⟩
  obtain ⟨_,_,p,r⟩ := top₀.st.reaches top₀.kh _ ik _ ⟨_,_,top₀.cell,tc⟩
  exact ⟨_,p,_,.inl r⟩

theoremₛ adjoin (p : Map_d V i k f) (tc : Le_d t c) :
    ∃ j b B g h, Cell_d V j b B ∧ Map_d V i j g ∧ Map_d V j k h ∧
      Product_d g h f ∧ SeesCap M b c h t := by
  have st := top₀.st
  obtain ⟨_,_,ci⟩ := st.cell (st.down top₀.kh p.1)
  obtain ⟨_,q,s⟩ := top₀.seen p.1 ci tc
  obtain ⟨_,_,_,_,r,u,v,l,m⟩ := lower_join st top₀.kh top₀.lim p q
  have jh := st.down top₀.kh r.1
  obtain ⟨_,_,cj⟩ := st.cell jh
  exact ⟨_,_,_,_,_,cj,u,r,l,s.pull m (st.arrow jh ci cj v)
    (st.arrow top₀.kh cj top₀.cell r) (st.arrow top₀.kh ci top₀.cell q)⟩

theoremₛ adjoin_two (p : Map_d V i k f) (tc : Le_d t c) (sc : Le_d s c) :
    ∃ j b B g h, Cell_d V j b B ∧ Map_d V i j g ∧ Map_d V j k h ∧
      Product_d g h f ∧ SeesCap M b c h t ∧ SeesCap M b c h s := by
  obtain ⟨_,_,_,_,_,cj,u,v,e,r⟩ := top₀.adjoin p tc
  obtain ⟨_,_,_,_,_,cl,w,x,d,q⟩ := top₀.adjoin v sc
  have st := top₀.st
  have lh := st.down top₀.kh x.1
  obtain ⟨_,a₀,m⟩ := cap_refine st lh u w e d
  exact ⟨_,_,_,_,_,cl,a₀,x,m,r.pull d (st.arrow lh cj cl w)
    (st.arrow top₀.kh cl top₀.cell x) (st.arrow top₀.kh cj top₀.cell v),q⟩

end CapLimit

end InfinitaryCombinatorics.Jensen.MorassTwo
