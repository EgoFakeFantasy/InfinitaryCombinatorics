import MorassWitnessImage

/-! # Verifying every lower test

An arbitrary lower carrier has its collapse at or below itself.
At a first covering cut the strict bound on the collapse comes
from minimality of coverage.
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

theoremₛ CarrierStage_d.restrict (h : CarrierStage_d (pairs Z) ω κ U V D R F Q i X)
    (seg : Seg_d R F t) : CarrierStage_d (pairs Z) ω κ U V D R t Q i X := by
  constructor
  · intro q fq sub b bq c cq r g
    exact h.1 _ fq sub _ bq _ cq _ (seg.trans g)
  rintro q fq sub r ⟨e,et,on',p⟩
  have cut : Pred_d R F e r := by
    intro z
    rw [p z]
    exact ⟨fun m => ⟨seg.1 _ m.1,m.2⟩,fun m => ⟨seg.2 e et z m.1 m.2,m.2⟩⟩
  exact h.2 _ fq sub _ ⟨e,seg.1 _ et,on',cut⟩

namespace Witness
variable (lit : Witness Z ω T A κ β U L B W E s p i X Q)
include lit

theoremₛ lower_family : LowerFamily_d (pairs Z) ω A κ β X i := by
  intro η hb hx kh V N D R F v b
  have arc := lit.top.arc
  have a := lit.lower hb hx kh v b
  refine ⟨a.recover lit.sub,?_⟩
  rintro r q ⟨active,fin,_,qx,kq⟩ H J h g
  have seg := (active.earlier (arc.good b).ord).1
  have c := a.2 q fin (sub_comp qx lit.sub) r (active.mono lit.sub) H h
  refine ⟨lit.trace_image b seg fin kq h g c.1 ?_,
    fun _ _ bx => a.exact lit.sub (lit.sub _ bx) seg fin qx h g⟩
  intro G f _ _ gv ζ C u
  rcases gv with rfl|m
  · exact (v.same u arc.hw).1 ▸ hb
  exact lit.top.sm.2.1.transitive _ hb _ (u.strict v arc.hw m)

theoremₛ reflect (l : FirstSpan_d (pairs Z) ω A κ α V N D R F t)
    (sm : SmallLimit_d (pairs Z) ω κ α) (ab : M.MemberSubset α β)
    (aq : M.mem α Q) (cut : Slice_d X V Y)
    (a : CarrierStage_d (pairs Z) ω κ U V D R t Q i X) :
    CutReflection_d (pairs Z) ω κ α V D R t Y i := by
  have arc := lit.top.arc
  have src := arc.good l.1
  have au := sub_comp ab lit.top.loc.2.1
  rintro r q ⟨active,fin,_,qy,kq⟩ H J h g
  have qx := sub_comp qy cut.left
  have old := active.earlier (src.ord.sub l.2.2.2.1.1)
  have c := a.2 q fin (sub_comp qx lit.sub) r (active.mono (sub_comp cut.left lit.sub)) H h
  obtain ⟨b,ba,bd⟩ := l.bound arc sm lit.top.base.wk old fin h (h.2.1.2.1 _ kq)
  obtain ⟨d,da,dx,hb⟩ := c.2 _ aq ⟨b,ba,au _ ba,bd⟩
  refine ⟨⟨d,da,(cut _).mpr ⟨dx,l.2.1 _ da⟩,hb⟩,
    fun _ m n => a.exact lit.sub aq old.1 fin qx h g _ m (cut.left _ n),?_⟩
  obtain ⟨G,m,f,iso,tg,_,ctrl⟩ := hull_control arc l sm lit.top.base.wk old fin kq h
  obtain ⟨ζ,za,C,_,_,_,v,_⟩ := ctrl.2.2.2
  have gv := layer_inside v arc l.1 l.2.1 za
  have low : VisibleReduction_d X H J := by
    apply lit.trace_image l.1 (l.2.2.2.1.trans old.1) fin kq h g c.1
    intro G' f' iso' tg' _ ζ' C' v'
    obtain ⟨rfl,_⟩ := mc_map_unique_l (ZF.models_kpi_l Z)
      iso.toMc_map_d iso'.toMc_map_d tg tg'
    exact (v.same v' arc.hw).1 ▸ ab _ za
  obtain ⟨gx,hit⟩ := (visible_reduction_iff Z iso tg).mp low
  refine (visible_reduction_iff Z iso tg).mpr ⟨(cut _).mpr ⟨gx,gv⟩,?_⟩
  exact fun x y e => (hit x y e).trans (slice_mem cut (src.tr _ gv _ (iso.function.bound_l e).2))

end Witness

end InfinitaryCombinatorics.Jensen.Morass
