import MorassTwoTwinClose

/-! # Composing the two pullback squares along an upper product

Vertical actions compose on their actual point graphs. The middle
point may carry jumps inherited from lower levels, so the proof
uses the pullback property alone.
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

variable {Γ Λ Δ Ω χ ρ π Q' P' H' N' S' X' Y' : M.Domain}

theoremₛ MarkPullback_d.compose (p₀ : MarkPullback_d t f g m) (q₀ : MarkPullback_d s g h n)
    (at' : Arrow_d σ β t) (as' : Arrow_d β γ s) (ar : Arrow_d σ γ r)
    (am : Arrow_d u v m) (an' : Arrow_d v w n) (ad : Arrow_d u w d)
    (upper : Product_d t s r) (lower : Product_d m n d) : MarkPullback_d r f h d := by
  constructor
  · intro i x k z ix ik xz
    obtain ⟨_,ij,jk⟩ := upper.middle at'.fn as'.fn ar.fn ik
    obtain ⟨_,xy,yz⟩ := lower.middle am.fn an'.fn ad.fn xz
    exact q₀.1 _ _ _ _ (p₀.1 _ _ _ _ ix ij xy) jk yz
  intro x k z xz kz
  obtain ⟨_,xy,yz⟩ := lower.middle am.fn an'.fn ad.fn xz
  obtain ⟨_,jy,jk⟩ := q₀.2 _ _ _ yz kz
  obtain ⟨_,ix,ij⟩ := p₀.2 _ _ _ xy jy
  exact ⟨_,ix,upper _ _ _ ij jk⟩

theoremₛ CarriesMark_d.compose (p₀ : CarriesMark_d D m x y f g t)
    (q₀ : CarriesMark_d D n y z g h s)
    (st : Stage Z D N) (xn : M.mem x N) (yn : M.mem y N) (zn : M.mem z N)
    (mul : Vertical_d D a m n e) (xa : M.mem x a)
    (at' : Arrow_d σ β t) (as' : Arrow_d β γ s) (ar : Arrow_d σ γ r)
    (upper : Product_d t s r) : CarriesMark_d D e x z f h r := by
  obtain ⟨u,p,l⟩ := p₀
  obtain ⟨v,q,t₀⟩ := q₀
  obtain ⟨_,_,cx⟩ := st.cell xn
  obtain ⟨_,_,cy⟩ := st.cell yn
  obtain ⟨_,_,cz⟩ := st.cell zn
  have au := p.arrow st xn yn cx cy
  have av := q.arrow st yn zn cy cz
  obtain ⟨d,ad,lower⟩ := arrow_product Z au av
  refine ⟨d,⟨mul.1 _ _ _ (.inr xa) p.1 q.1,?_,_,_,_,_,cx,cz,ad⟩,
    l.compose t₀ at' as' ar au av ad upper lower⟩
  intro i k lab ik
  obtain ⟨_,ij,jk⟩ := lower.middle au.fn av.fn ad.fn ik
  have mid : Label_d D y _ := ⟨_,_,cy,(au.fn.bound_l ij).2⟩
  exact mul.2.1 _ _ _ _ _ (.inr xa) lab p.1 (p.2.1 _ _ lab ij) (q.2.1 _ _ mid jk)

theoremₛ TwinGap_d.compose (p₀ : TwinGap_d f x y z w) (q₀ : TwinGap_d g y u w v)
    (Z : M.Models ZF) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (oc : M.IsOrdinal c)
    (af : Arrow_d a b f) (ag : Arrow_d b c g) (ah : Arrow_d a c h)
    (mul : Product_d f g h) : TwinGap_d h x u z v := by
  obtain ⟨xz,_,fix,xy,zw,s⟩ := p₀
  obtain ⟨_,uv,stay,yu,wv,t⟩ := q₀
  refine ⟨xz,uv,?_,mul _ _ _ xy yu,mul _ _ _ zw wv,?_⟩
  · intro i ix
    exact mul _ _ _ (fix _ ix) (stay _ ((af.strict (fix _ ix) xy).mp ix))
  intro i
  constructor
  · intro gap
    obtain ⟨_,e,_⟩ := id gap
    obtain ⟨_,ij,_⟩ := mul.middle af.fn ag.fn ah.fn e
    rcases gap.factors Z af ag ah oc mul ij with l|l
    · exact (s _).mp l
    rcases (t _).mp l with rfl|rfl
    · exact .inl (af.inj Z oa ij xy)
    exact .inr (af.inj Z oa ij zw)
  exact fun d => ((s _).mpr d).lift_first af ag ah ob mul

end InfinitaryCombinatorics.Jensen.MorassTwo
