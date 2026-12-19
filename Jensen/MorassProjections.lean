import MorassProjectAnchor

/-! # Uniqueness and factorization of the projected arrows

Above the chosen anchor use the projected interval test at a cofinal
thread. Below it use uniqueness on an initial segment. Thus every
projection reads all strict predecessors and is independent of the
chosen anchor.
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

namespace Fan
variable (fan : Fan Z G D h S y Q i k g x a)
include fan

theoremₛ carry (p₀ : Projection_d G D h S i k g x s f)
    (ux : M.mem u x) (m : AnchorAt_d G D h S i k g s u w c r l) :
    Rd_entry_d c l f := by
  obtain ⟨mf,t,tx,z,d,p,v,b,no,dv,st⟩ := p₀
  have sh := m.2.2.1.1.idx m.2.2.2
  have ks := mf.1
  rcases fan.xo.compare_eq_l Z.1 ux tx with eq|ut|tu
  · subst u
    obtain rfl := fan.single _ _ _ b.1 m.1
    obtain rfl := (fan.prep.1.order fan.ih m.2.1 b.2.1).2.mp rfl
    obtain rfl := fan.unique (fan.zy tx b.1) m.2.2.1 b.2.2.1
    exact m.2.2.1.1.eq b.2.2.2 m.2.2.2 ▸ dv
  · exact (fan.pins_ray tx ut m b).lift fan.toStage sh ks m.2.2.2 b.2.2.2 mf dv
  have ray := fan.pins_ray ux tu b m
  obtain ⟨e,me,dv',cl⟩ := ray.2.2.2 _ _ _ ks b.2.2.2 m.2.2.2
  have fill := fan.prep.stall fan.toStage fan.law fan.old
    (fan.nodes.2.2 _ (fan.zy ux m.1)).1 m.2.2.1 fan.ih fan.recd m.1 tu b.1
    m.2.1 b.2.1 sh ks no me cl m.2.2.2
  obtain ⟨l',cl'⟩ := fan.toStage.get sh mf (m.2.2.1.1.point ray.2.1)
  exact (fill.value fan.toStage sh me mf dv' dv cl cl' st ray.lt).symm ▸ cl'

theoremₛ unique_projection (p₀ : Projection_d G D h S i k g x s f)
    (p₁ : Projection_d G D h S i k g x s r) : f = r := by
  have b₀ := p₀
  have b₁ := p₁
  obtain ⟨mf,t,tx,z,d,p,v,b,_,dv,st⟩ := b₀
  obtain ⟨mr,u,ux,w,c,q,l,m,_,cl,su⟩ := b₁
  have sh := b.2.2.1.1.idx b.2.2.2
  have cl' := fan.carry p₀ ux m
  have dv' := fan.carry p₁ tx b
  rcases fan.xo.compare_eq_l Z.1 tx ux with eq|tu|ut
  · subst t
    obtain rfl := (fan.prep.1.order fan.ih m.2.1 b.2.1).2.mp rfl
    obtain rfl := fan.value sh mf cl' dv
    exact fan.straight_unique sh mf mr cl' cl st su
  · exact fan.straight_unique sh mf mr cl' cl
      (st.raise fan.toStage sh mf dv cl' (fan.pins_ray ux tu b m).lt) su
  exact fan.straight_unique sh mf mr dv dv' st
    (su.raise fan.toStage sh mr cl dv' (fan.pins_ray tx ut m b).lt)

theoremₛ factor_projection (p₀ : Projection_d G D h S i k g x s f)
    (p₁ : Projection_d G D h S i k g x l r) (sl : M.mem s l) :
    ∃ n, Map_d D s l n ∧ Product_d f n r := by
  obtain ⟨mr,t,tx,z,d,p,v,b,no,dv,st⟩ := p₁
  have hp := b.2.2.1.1
  have lh := hp.idx b.2.2.2
  obtain ⟨e,n,me,mn,c⟩ := fan.factor lh p₀.1.1 sl mr
  obtain ⟨u,du,uv⟩ := fan.mid lh me mn mr c dv
  obtain ⟨w,sw⟩ := hp.get (fan.down lh sl)
  obtain rfl := fan.uniq lh ⟨n,mn,uv⟩ (hp.edge sl sw b.2.2.2)
  have e₀ : Projection_d G D h S i k g x s e :=
    ⟨me,t,tx,z,d,p,_,⟨b.1,b.2.1,b.2.2.1,sw⟩,no.earlier (fan.ord.mem lh) sl,du,
      st.factor fan.toStage lh me mn mr c du dv⟩
  obtain rfl := fan.unique_projection p₀ e₀
  exact ⟨n,mn,c⟩

end Fan

end InfinitaryCombinatorics.Jensen.Morass
