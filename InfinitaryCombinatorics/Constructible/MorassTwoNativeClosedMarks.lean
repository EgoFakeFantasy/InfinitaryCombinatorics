import InfinitaryCombinatorics.Constructible.MorassTwoNativeWindow
import InfinitaryCombinatorics.Constructible.MorassTwoClosedWindow

/-! # Reading the two pullbacks with one common upper map

The same upper code witnesses both squares in either direction.
The extension also supplies native order embeddings of the entire
two label orders into rows of width below the internal cardinal.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Morass
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.MorassTwo
open InfinitaryCombinatorics.MorassTwo

universe u v
open InfinitaryCombinatorics.Jensen.Thinning

namespace Ordinals

variable {M : Structure.{v}} {E : Ordinals.{u,v} M} {σ τ δ β ν α κ θ γ ξ η μ : Ordinal.{u}}
variable {D U i j k x y z w f g p q t s m n e d a b r u' v' l : M.Domain}

theorem carries_mark_iff {N A B : M.Domain}
    {f₀ : σ.ToType ↪o δ.ToType} {s₀ : σ.ToType ↪o β.ToType}
    {g₀ : β.ToType ↪o ν.ToType}
    (st : Stage E.zf D N) (xn : M.mem x N) (yn : M.mem y N)
    (cx : Cell_d D x (E.val δ) A) (cy : Cell_d D y (E.val ν) B)
    (ff : E.Represents f f₀) (gg : E.Represents g g₀) (ss : E.Represents s s₀) :
    CarriesMark_d D m x y f g s ↔
      ∃ d, ∃ d₀ : δ.ToType ↪o ν.ToType, PointGraph_d D x y m d ∧ E.Represents d d₀ ∧
        ∀ u v, d₀ u = g₀ v ↔ ∃ r, f₀ r = u ∧ s₀ r = v := by
  constructor
  · rintro ⟨d,pg,sq⟩
    obtain ⟨_,dd⟩ := represents_iff.mpr (pg.arrow st xn yn cx cy)
    exact ⟨d,_,pg,dd,(ff.mark_pullback ss dd gg).mp sq⟩
  rintro ⟨d,_,pg,dd,sq⟩
  exact ⟨d,pg,(ff.mark_pullback ss dd gg).mpr sq⟩

theorem twin_arc_iff {N A B C G : M.Domain}
    {f₀ : σ.ToType ↪o δ.ToType} {s₀ : σ.ToType ↪o β.ToType}
    {g₀ : β.ToType ↪o ν.ToType} {p₀ : τ.ToType ↪o ξ.ToType}
    {t₀ : τ.ToType ↪o γ.ToType} {q₀ : γ.ToType ↪o η.ToType}
    (st : Stage E.zf D N) (xn : M.mem x N) (yn : M.mem y N) (zn : M.mem z N) (wn : M.mem w N)
    (cx : Cell_d D x (E.val δ) A) (cy : Cell_d D y (E.val ν) B)
    (cz : Cell_d D z (E.val ξ) C) (cw : Cell_d D w (E.val η) G)
    (ff : E.Represents f f₀) (gg : E.Represents g g₀) (pp : E.Represents p p₀)
    (qq : E.Represents q q₀) (ss : E.Represents s s₀) (tt : E.Represents t t₀) :
    TwinArc_d D U i j x y z w f g p q s t ↔
      ∃ a A c C m h, Cell_d U i a A ∧ Cell_d U j c C ∧ Leg_d U i j m ∧
        LevelMap_d a c m h ∧ TwinGap_d h x y z w ∧
        (∃ d, ∃ d₀ : δ.ToType ↪o ν.ToType, PointGraph_d D x y m d ∧ E.Represents d d₀ ∧
          ∀ u v, d₀ u = g₀ v ↔ ∃ r, f₀ r = u ∧ s₀ r = v) ∧
        (∃ e, ∃ e₀ : ξ.ToType ↪o η.ToType, PointGraph_d D z w m e ∧ E.Represents e e₀ ∧
          ∀ u v, e₀ u = q₀ v ↔ ∃ r, p₀ r = u ∧ t₀ r = v) := by
  constructor
  · rintro ⟨a,A,c,C,m,h,l,r,b,v,gap,u,d⟩
    exact ⟨a,A,c,C,m,h,l,r,b,v,gap,(carries_mark_iff st xn yn cx cy ff gg ss).mp u,
      (carries_mark_iff st zn wn cz cw pp qq tt).mp d⟩
  rintro ⟨a,A,c,C,m,h,l,r,b,v,gap,u,d⟩
  exact ⟨a,A,c,C,m,h,l,r,b,v,gap,(carries_mark_iff st xn yn cx cy ff gg ss).mpr u,
    (carries_mark_iff st zn wn cz cw pp qq tt).mpr d⟩

theorem closed_pair {H J P Q A B : M.Domain}
    (base : Base E.zf (E.val omega0) (E.val κ))
    (op : OpenTower_d (pairs E.zf) (E.val κ) D (E.val α) U H)
    (root : Rooted_d U H) (moves : BottomMoves_d U H)
    (marks : TwinMarked_d D (E.val α) U H J P Q A B (E.val δ) (E.val γ))
    (left : MarksOnto_d P A (E.val δ)) (right : MarksOnto_d Q B (E.val γ)) :
    ∃ ξ < κ, α < ξ ∧ ∃ F T g h, TwinLimit_d (pairs E.zf) (E.val κ) D (E.val α)
      U H P Q A B (E.val δ) (E.val γ) F T (E.val ξ) g h ∧
      ∃ ν < κ, ∃ η < κ, ∃ g₀ : δ.ToType ↪o ν.ToType, ∃ h₀ : γ.ToType ↪o η.ToType,
        E.Represents g g₀ ∧ E.Represents h h₀ := by
  obtain ⟨F,T,_,g,h,end₀⟩ := op.twin_limit base root moves marks left right
  obtain ⟨top,ax,⟨_,_,c,xl⟩,_,_,⟨_,_,cg,ag⟩,⟨_,_,ch,ah⟩,_⟩ := id end₀
  obtain ⟨_,_,t,_⟩ := top.top c
  have low := (t.upper base.ord).low
  have xn := low.down t.2.1.predecessor_mem xl
  obtain ⟨ξ,xk,rfl⟩ := (E.members κ _).mp (base.ord.transitive _ t.1 _ xl)
  obtain ⟨ν,nk,rfl⟩ := (E.members κ _).mp (t.2.2.2.1 _ (low.down xn ax) _ _ cg)
  obtain ⟨η,ek,rfl⟩ := (E.members κ _).mp (t.2.2.2.1 _ xn _ _ ch)
  obtain ⟨g₀,gg⟩ := represents_iff.mpr ag
  obtain ⟨h₀,hh⟩ := represents_iff.mpr ah
  exact ⟨ξ,xk,E.lt.mp ax,F,T,g,h,end₀,ν,nk,η,ek,g₀,h₀,gg,hh⟩

end Ordinals
end InfinitaryCombinatorics.Constructible
