import CondenseSection

/-! # The range of the limit map is a level

Take the ordinal part of the transitive collapse. The local heights
are strictly below it, since each marked image in turn belongs to a
larger one. They are cofinal in it, so its layer is the whole range. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U V B D W R s t r v X Y T j m n p q a b x y z w i k e f β d c u l α A C L N E F P Q o G H J K O S γ δ η ξ i' x' y' k' a' b' c' d' p' q' r' s' t' z' w' m' v' G' : M.Domain}
open YesMetaZFC.SetTheory.Internal

variable {Z : M.Models ZF} {D₀ : Nat}

namespace LimitMap
variable (h : LimitMap Z ω γ U L X T j)
include h

theoremₛ lower (ht : Height_d T ξ) (w : Layer_d (pairs Z) ω η W R)
    (wt : M.mem W T) : M.mem η ξ := by
  obtain ⟨_,_,_,_,r,m,k⟩ := h.earlier wt
  have t := w.strict r h.hw k
  exact (ht η).mpr ⟨h.tr _ m _ ((r.stage h.hw).2.2.2.sub _ t),w.ord⟩

theoremₛ cofinal (ht : Height_d T ξ) (ax : M.mem α ξ) :
    ∃ η W R, M.mem η γ ∧ M.mem η ξ ∧ Layer_d (pairs Z) ω η W R ∧
      M.mem W T ∧ M.mem α η := by
  obtain ⟨m,o⟩ := (ht _).mp ax
  obtain ⟨η,W,R,b,r,t,k⟩ := h.earlier m
  exact ⟨η,W,R,b,h.lower ht r t,r,t,((r.stage h.hw).2.2.2 _).mpr ⟨k,o⟩⟩

theoremₛ range : ∃ ξ S, M.MemberSubset ξ γ ∧ Layer_d (pairs Z) ω ξ T S := by
  have K := ZF.modelsKP Z
  have wo := h.hw.isOrdinal K
  obtain ⟨ξ,o,ht⟩ := KP.ordinal_part_l K h.tr
  have bound : M.MemberSubset ξ γ := by
    intro α ax
    obtain ⟨_,_,_,e,_,_,_,k⟩ := h.cofinal ht ax
    exact h.layer.ord.transitive _ e _ k
  have wx : M.mem ω ξ := by
    obtain ⟨_,_,m⟩ := h.hw.1.1
    obtain ⟨_,e⟩ := h.map (h.closed.1 _ m)
    obtain ⟨_,_,_,_,r,t,_⟩ := h.earlier (h.tar e)
    exact sub_lt Z wo r.1 (h.lower ht r t) o
  have limit : M.IsLimitOrdinal ξ := by
    refine ⟨o,⟨ω,wx⟩,?_⟩
    intro α ax
    obtain ⟨η,_,_,_,e,_,_,k⟩ := h.cofinal ht ax
    exact ⟨η,e,k⟩
  obtain ⟨Q,S,q⟩ := layer_ex Z o (o.transitive _ wx)
  have eq : T = Q := by
    apply Z.1.eq_of_same_members
    intro x
    constructor
    · intro m
      obtain ⟨_,_,_,_,r,t,k⟩ := h.earlier m
      exact (r.grows q h.hw (h.lower ht r t)).1 x k
    intro xq
    obtain ⟨_,_,_,d,v,k⟩ := ((q.limit wo wx limit).points x).mp xq
    obtain ⟨_,_,_,_,_,r,t,e⟩ := h.cofinal ht d
    exact h.tr _ t _ ((v.grows r h.hw e).1 _ k)
  exact ⟨ξ,S,bound,eq.symm ▸ q⟩

theoremₛ order (r : Layer_d (pairs Z) ω ξ T S) : Respects_d j L S := by
  intro x y a b e f
  have xx := h.src e
  have yx := h.src f
  obtain ⟨_,V,_,d,v,vx,xv,yv⟩ := h.two (h.sub _ xx) (h.sub _ yx)
  obtain ⟨W,k⟩ := h.map vx
  obtain ⟨Y,cut⟩ := slice_ex Z X V
  obtain ⟨_,_,_,_,w,c,read⟩ := h.part d v k cut
  have g := (read _ _).mpr ⟨(cut _).mpr ⟨xx,xv⟩,e⟩
  have t := (read _ _).mpr ⟨(cut _).mpr ⟨yx,yv⟩,f⟩
  have right := w.grows r h.hw (w.strict r h.hw (h.tar k))
  exact ((v.grows h.layer h.hw d).test xv yv).trans
    ((c.2.1 _ _ _ _ g t).trans
      (right.test (c.1.function.bound_l g).2 (c.1.function.bound_l t).2).symm)

theoremₛ pull (e : Rd_entry_d x y j) (yo : M.IsOrdinal y) : M.IsOrdinal x := by
  have xu := h.sub _ (h.src e)
  obtain ⟨_,V,_,d,v,vx,xv,_⟩ := h.two xu xu
  obtain ⟨W,k⟩ := h.map vx
  obtain ⟨Y,cut⟩ := slice_ex Z X V
  obtain ⟨_,_,_,_,_,c,read⟩ := h.part d v k cut
  exact c.2.2.1 _ _ ((read _ _).mpr ⟨(cut _).mpr ⟨h.src e,xv⟩,e⟩) yo

end LimitMap

end InfinitaryCombinatorics.Jensen.Fine
