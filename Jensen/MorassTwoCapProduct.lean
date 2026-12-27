import MorassTwoCapAction

/-! # Vertical products of capped arrows

The ordinary product determines the action below the endpoint.
The second extended map applied to the first endpoint label gives
the new label. These two data characterize the vertical product.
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

theoremₛ CapValue_d.compose (p : CapValue_d a f t x y) (Z : M.Models ZF)
    (af : Arrow_d a b f) (ag : Cap_d b c g s) (h₀ : Product_d f g h) (e : CapValue_d b g s t w)
    (q : CapValue_d b g s y z) : CapValue_d a h w x z := by
  rcases p with p|⟨rfl,rfl⟩
  · exact .inl (h₀ _ _ _ p (q.proper Z (af.fn.bound_l p).2))
  exact .inr ⟨rfl,ag.value Z q e⟩

theoremₛ Cap_d.product (p : Cap_d a b f t) (Z : M.Models ZF) (ob : M.IsOrdinal b)
    (q : Cap_d b c g s) (r : Arrow_d a c h) (h₀ : Product_d f g h)
    (e : CapValue_d b g s t w) : Cap_d a c h w := by
  refine ⟨r,q.bound e,?_⟩
  intro x z xz
  obtain ⟨_,xy⟩ := p.1.get (r.fn.bound_l xz).1
  obtain ⟨_,yz⟩ := q.1.get (p.1.fn.bound_l xy).2
  rw [r.eq xz (h₀ _ _ _ xy yz)]
  exact q.strict Z ob (.inl yz) e (p.2.2 _ _ xy)

namespace Capped
variable (lift₀ : Capped Z D H a b f t m)
include lift₀

theoremₛ level_map : LevelMap_d a b m f :=
  ⟨lift₀.cap.1,fun _ _ p => (lift₀.below (lift₀.cap.1.fn.bound_l p).1).mpr p⟩

theoremₛ equal (other : Capped Z D H a b f t n) : Equal_d D a m n :=
  ⟨fun _ _ l e => (other.level l).mpr ((lift₀.level l).mp e),
    fun _ _ _ l p e => (other.point l p).mpr ((lift₀.point l p).mp e),
    fun _ _ _ _ l p e => (other.image l p).mpr ((lift₀.image l p).mp e)⟩

theoremₛ vertical (second : Capped Z D H b c g s n) (out : Capped Z D H a c h w o)
    (mul : Product_d f g h) (lastVal : CapValue_d b g s t w) : Vertical_d D a m n o := by
  have em := lift₀.embedding
  refine ⟨?_,?_,?_⟩
  · intro i u v ia p q
    exact (out.level ia).mpr (((lift₀.level ia).mp p).compose Z lift₀.cap.1 second.full mul
      CapValue_d.top ((second.level (em.le ia p)).mp q))
  · intro i j x y z ia l k p q
    exact (out.point ia l).mpr (((lift₀.point ia l).mp p).compose Z lift₀.cap.1 second.cap mul
      lastVal ((second.point (em.le ia k) (em.label ia k l p)).mp q))
  intro i j u v e r d ja l iu jv p q
  have leg := em.leg ja iu jv l p
  obtain ⟨z,u',z',h₀,ii',zz',r₀⟩ := (lift₀.image ja l).mp p
  have eq := lift₀.cap.1.eq ((lift₀.below (ja.below lift₀.oa l.1)).mp iu) ii'
  subst u'
  obtain ⟨_,u'',z'',r₁,ii'',zz'',d₀⟩ := (second.image (em.le ja jv) leg).mp q
  obtain rfl := r₀.value Z r₀.hit r₁.hit
  exact (out.image ja l).mpr ⟨_,_,_,h₀,mul _ _ _ ii' ii'',
    zz'.compose Z lift₀.cap.1 second.cap mul lastVal zz'',d₀⟩

theoremₛ vertical_iff (second : Capped Z D H b c g s n) (out : Capped Z D H a c h w o) :
    Vertical_d D a m n o ↔ Product_d f g h ∧ CapValue_d b g s t w := by
  refine ⟨fun r => ⟨lift₀.level_map.product second.level_map out.level_map out.embedding r,?_⟩,
    fun h₀ => lift₀.vertical second out h₀.1 h₀.2⟩
  have aa : Le_d a a := .inl rfl
  have bb : Le_d b b := .inl rfl
  have l := (lift₀.rows.label lift₀.src).mpr aa
  have p := (lift₀.rows.label lift₀.dst).mpr lift₀.cap.2.1
  obtain ⟨_,_,q,_⟩ := second.functions.point bb second.last p
  rw [← out.embedding.point_eq aa l (r.2.1 _ _ _ _ _ aa l lift₀.last lift₀.endpoint q) out.endpoint]
  exact (second.point bb p).mp q

end Capped

end InfinitaryCombinatorics.Jensen.MorassTwo
