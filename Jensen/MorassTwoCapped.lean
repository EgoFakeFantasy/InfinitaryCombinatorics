import MorassTwoCapCode

/-! # Reading a capped arrow on the endpoint diagram

Eliminate the coding space from the three actions. At every
horizontal level i ≤ a the point action is the same extended map.
The image of a horizontal arrow is determined by two values.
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

theoremₛ CapImage_d.read (h : CapImage_d a f t i e q) (Z : M.Models ZF)
    (cap : Cap_d a b f t) (d : Tip_d i z e) (p : Rd_entry_d i u f)
    (r : CapValue_d a f t z v) : Tip_d u v q := by
  obtain ⟨_,_,_,d',p',r',s⟩ := h
  obtain rfl := d.value Z d.hit d'.hit
  obtain rfl := cap.1.eq p p'
  obtain rfl := cap.value Z r r'
  exact s

structure Capped (Z : M.Models ZF) (D H a b f t m : M.Domain) : Prop where
  rows : TipRows Z D H
  src : M.mem a H
  dst : M.mem b H
  cap : Cap_d a b f t
  level : ∀ {i j}, Le_d i a → (Level_d m i j ↔ CapValue_d a f b i j)
  point : ∀ {i x y}, Le_d i a → Label_d D i x → (Point_d m i x y ↔ CapValue_d a f t x y)
  image : ∀ {i j e q}, Le_d j a → Leg_d D i j e → (Image_d m i j e q ↔ CapImage_d a f t i e q)

theoremₛ Cap_d.send (cap : Cap_d a b f t) (ctx : TipRows Z D H)
    (ah : M.mem a H) (bh : M.mem b H) (ja : Le_d j a)
    (l : Leg_d D i j e) (p : CapValue_d a f b i u) (r : CapValue_d a f b j v)
    (d : CapImage_d a f t i e q) : Leg_d D u v q := by
  have oa := ctx.ord.mem ah
  have full := full_cap cap.1
  obtain ⟨ij,z,iz,zj,h⟩ := (ctx.arrow (ja.inside ctx.ord ah)).mp l
  obtain ⟨_,_,w,h',p',r',s⟩ := d
  obtain rfl := h.value Z h.hit h'.hit
  obtain rfl := cap.1.eq (p.proper Z (ja.below oa ij)) p'
  exact (ctx.arrow ((full.bound r).inside ctx.ord bh)).mpr
    ⟨full.strict Z oa p r ij,w,cap.mono Z oa (.inl p') r' iz,cap.under Z oa r' r zj,s⟩

theoremₛ CapCode_d.capped (code : CapCode_d W a b f t m) (ctx : TipRows Z D H)
    (bound : Space D H W K) (ah : M.mem a H) (bh : M.mem b H) (cap : Cap_d a b f t) :
    Capped Z D H a b f t m := by
  have h := code.picture Z ctx.ord bound
  have full := full_cap cap.1
  refine ⟨ctx,ah,bh,cap,?_,?_,?_⟩
  · intro i j ia
    exact (h.level _ _ (ia.inside ctx.ord ah)).trans
      ⟨And.right,fun p => ⟨bound.level _ ((full.bound p).inside ctx.ord bh),p⟩⟩
  · intro i x y ia l
    exact (h.point _ _ _ (ia.inside ctx.ord ah) l).trans
      ⟨And.right,fun p => ⟨bound.level _ ((cap.bound p).inside ctx.ord bh),p⟩⟩
  intro i j e q ja l
  apply (h.image _ _ _ _ (ja.inside ctx.ord ah) l).trans
  refine ⟨And.right,fun p => ⟨?_,p⟩⟩
  obtain ⟨_,u⟩ := full.get (.inr (ja.below (ctx.ord.mem ah) l.1))
  obtain ⟨_,v⟩ := full.get ja
  exact bound.arrow _ _ _ (cap.send ctx ah bh ja l u v p)

namespace Capped
variable (lift₀ : Capped Z D H a b f t m)
include lift₀

theoremₛ oa : M.IsOrdinal a := lift₀.rows.ord.mem lift₀.src
theoremₛ ob : M.IsOrdinal b := lift₀.rows.ord.mem lift₀.dst
theoremₛ full : Cap_d a b f b := full_cap lift₀.cap.1

theoremₛ below (ia : M.mem i a) : Level_d m i u ↔ Rd_entry_d i u f :=
  (lift₀.level (.inr ia)).trans ⟨fun e => e.proper Z ia,Or.inl⟩

theoremₛ last : Level_d m a b := (lift₀.level (.inl rfl)).mpr .top

theoremₛ endpoint : Point_d m a a t :=
  (lift₀.point (.inl rfl) ((lift₀.rows.label lift₀.src).mpr (.inl rfl))).mpr .top

theoremₛ point_below (ia : M.mem i a) (l : Label_d D i x) :
    Point_d m i x y ↔ Rd_entry_d x y f :=
  (lift₀.point (.inr ia) l).trans
    ⟨fun e => e.proper Z (((lift₀.rows.label (lift₀.rows.ord.transitive _ lift₀.src _ ia)).mp l).inside lift₀.oa ia),
      Or.inl⟩

theoremₛ read (ja : Le_d j a) (l : Leg_d D i j e) (d : Tip_d i z e)
    (p : Rd_entry_d i u f) (r : CapValue_d a f t z v) :
    Image_d m i j e q ↔ Tip_d u v q :=
  (lift₀.image ja l).trans ⟨fun h => h.read Z lift₀.cap d p r,fun h => ⟨_,_,_,d,p,r,h⟩⟩

end Capped

end InfinitaryCombinatorics.Jensen.MorassTwo
