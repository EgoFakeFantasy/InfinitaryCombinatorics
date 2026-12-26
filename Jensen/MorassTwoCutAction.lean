import MorassTwoPlot
import MorassCuts

/-! # How a lower arrow acts on cuts

For an increasing arrow f use the downward closure of the image of
the initial segment c. This includes the empty cut and the entire
row. Taking f(c) would be wrong when f jumps at a limit.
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

theoremₛ Le_d.ord (h : Le_d x y) (oy : M.IsOrdinal y) : M.IsOrdinal x :=
  h.elim (fun e => e.symm ▸ oy) oy.mem

theoremₛ Le_d.sub (h : Le_d x y) (oy : M.IsOrdinal y) : M.MemberSubset x y :=
  fun _ m => h.below oy m

theoremₛ Le_d.of_sub (Z : M.Models ZF) (ox : M.IsOrdinal x) (oy : M.IsOrdinal y)
    (h : M.MemberSubset x y) : Le_d x y := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ox oy with e|m|m
  · exact .inl e
  · exact .inr m
  exact (KP.mem_irrefl_d (ZF.modelsKP Z) y (h _ m)).elim

theoremₛ Le_d.lt_of_not_rev (Z : M.Models ZF) (ox : M.IsOrdinal x) (oy : M.IsOrdinal y)
    (h : ¬ Le_d y x) : M.mem x y := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ox oy with e|m|m
  · exact (h (.inl e.symm)).elim
  · exact m
  exact (h (.inr m)).elim

theoremₛ Le_d.not_lt (p : Le_d x y) (Z : M.Models ZF) (oy : M.IsOrdinal y) :
    ¬ M.mem y x := fun m => KP.mem_irrefl_d (ZF.modelsKP Z) _ (p.below oy m)

theoremₛ Le_d.antisymm (p : Le_d x y) (Z : M.Models ZF) (oy : M.IsOrdinal y)
    (q : Le_d y x) : x = y :=
  q.elim Eq.symm fun l => (p.not_lt Z oy l).elim

theoremₛ Le_d.pred (Z : M.Models ZF) (h : M.SuccessorOf r x) :
    M.mem y r ↔ Le_d y x := by
  refine ⟨fun m => pred_cases Z h m,?_⟩
  rintro (rfl|l)
  · exact h.predecessor_mem
  exact (h _).mpr (.inl l)

set_predicate CutAction_d / morassTwoCutAction_m (f c d) in M :=
  ⟪∀ v, v ∈ d ↔ ∃ x ∈ c, ∃ y, rd_entry0_sat_l(x,y,f) ∧ Le_d(v,y)⟫

namespace CutAction_d

theoremₛ unique (h : CutAction_d f c d) (Z : M.Models ZF) (k : CutAction_d f c e) :
    d = e := Z.1.eq_of_same_members _ _ fun x => (h x).trans (k x).symm

theoremₛ make (Z : M.Models ZF) (af : Arrow_d u w f) (ow : M.IsOrdinal w)
    (ou : M.IsOrdinal u) (cu : Le_d c u) : ∃ d, Le_d d w ∧ CutAction_d f c d := by
  let I := pairs Z
  obtainₛ g, fn, read := ⟪x ∈ c ↦ y ∈ w | rd_entry0_sat_l(x,y,f)⟫ using I
  case total => exact fun _ m => af.get (cu.below ou m)
  case unique => exact fun _ _ _ _ m n => af.eq m n
  case bound => exact fun _ _ _ m => (af.fn.bound_l m).2
  have ag : Arrow_d c w g :=
    ⟨fn0_of_function_l (ZF.modelsKP Z) fn,fun _ _ _ _ m n =>
      af.strict ((read _ _).mp m).2 ((read _ _).mp n).2⟩
  obtain ⟨s,_,hs⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) ow
  obtain ⟨d,ds,cut⟩ := ag.cut Z ow hs
  refine ⟨d,(Le_d.pred Z hs).mp ds,fun v => (cut _).trans ?_⟩
  constructor
  · rintro ⟨x,y,p,h⟩
    obtain ⟨xc,e⟩ := (read x y).mp p
    exact ⟨x,xc,y,e,Or.symm h⟩
  rintro ⟨x,xc,y,e,h⟩
  exact ⟨x,y,(read _ _).mpr ⟨xc,e⟩,Or.symm h⟩

theoremₛ value (h : CutAction_d f c d) (af : Arrow_d u w f) (Z : M.Models ZF)
    (ou : M.IsOrdinal u) (oc : M.IsOrdinal c) (xy : Rd_entry_d x y f) :
    M.mem y d ↔ M.mem x c := by
  refine ⟨?_,fun xc => (h y).mpr ⟨x,xc,y,xy,.inl rfl⟩⟩
  intro yd
  obtain ⟨a,ac,b,ab,l⟩ := (h y).mp yd
  rcases l with rfl|yb
  · obtain rfl := af.inj Z ou xy ab
    exact ac
  exact oc.transitive _ ac _ ((af.strict xy ab).mpr yb)

theoremₛ bounded (h : CutAction_d f c d) (Z : M.Models ZF) (af : Arrow_d u w f)
    (ou : M.IsOrdinal u) (ow : M.IsOrdinal w) (cu : Le_d c u) : Le_d d w := by
  obtain ⟨_,dw,t⟩ := make Z af ow ou cu
  exact h.unique Z t ▸ dw

theoremₛ at_bound (h : CutAction_d f c d) (Z : M.Models ZF) (af : Arrow_d u w f)
    (ou : M.IsOrdinal u) (ow : M.IsOrdinal w) (xy : Rd_entry_d x y f)
    (cx : Le_d c x) : Le_d d y := by
  have xu := (af.fn.bound_l xy).1
  have dw := h.bounded Z af ou ow (.inr (cx.inside ou xu))
  have yo := ow.mem (af.fn.bound_l xy).2
  apply Le_d.of_sub Z (dw.ord ow) yo
  intro z zd
  obtain ⟨r,rc,s,rs,zs⟩ := (h z).mp zd
  exact zs.inside yo ((af.strict rs xy).mp (cx.below (ou.mem xu) rc))

theoremₛ strict (h : CutAction_d f c d) (k : CutAction_d f e l)
    (Z : M.Models ZF) (af : Arrow_d u w f) (ou : M.IsOrdinal u) (ow : M.IsOrdinal w)
    (eu : Le_d e u) (ce : M.mem c e) : M.mem d l := by
  obtain ⟨y,cy⟩ := af.get (eu.below ou ce)
  exact (k d).mpr ⟨c,ce,y,cy,h.at_bound Z af ou ow cy (.inl rfl)⟩

theoremₛ product (h : CutAction_d f c d) (k : CutAction_d g d e)
    (af : Arrow_d u v f) (ag : Arrow_d v w g) (at' : Arrow_d u w t) (p : Product_d f g t)
    (ow : M.IsOrdinal w) : CutAction_d t c e := by
  intro z
  constructor
  · intro ze
    obtain ⟨x,xd,y,xy,zy⟩ := (k z).mp ze
    obtain ⟨r,rc,s,rs,xs⟩ := (h x).mp xd
    obtain ⟨b,sb⟩ := ag.get (af.fn.bound_l rs).2
    have yb : Le_d y b := by
      rcases xs with rfl|l
      · exact .inl (ag.eq xy sb)
      exact .inr ((ag.strict xy sb).mp l)
    exact ⟨r,rc,b,p _ _ _ rs sb,zy.trans yb (ow.mem (ag.fn.bound_l sb).2)⟩
  rintro ⟨r,rc,b,rb,zb⟩
  obtain ⟨s,rs,sb⟩ := p.read af ag at' rb
  exact (k z).mpr ⟨s,(h s).mpr ⟨r,rc,s,rs,.inl rfl⟩,b,sb,zb⟩

theoremₛ fixed (af : Arrow_d u w f) (oc : M.IsOrdinal c) (fix : Fixed_d c f) :
    CutAction_d f c c := by
  intro z
  refine ⟨fun m => ⟨z,m,z,fix _ m,.inl rfl⟩,?_⟩
  rintro ⟨x,xc,y,xy,zy⟩
  obtain rfl := af.eq xy (fix _ xc)
  exact zy.inside oc xc

theoremₛ successor (af : Arrow_d u w f) (Z : M.Models ZF) (xy : Rd_entry_d x y f)
    (s : M.SuccessorOf c x) (t : M.SuccessorOf d y) (ow : M.IsOrdinal w) :
    CutAction_d f c d := by
  intro v
  rw [Le_d.pred Z t]
  refine ⟨fun l => ⟨x,s.predecessor_mem,y,xy,l⟩,?_⟩
  rintro ⟨a,ac,b,ab,vb⟩
  apply vb.trans _ (ow.mem (af.fn.bound_l xy).2)
  rcases pred_cases Z s ac with rfl|l
  · exact .inl (af.eq ab xy)
  exact .inr ((af.strict ab xy).mp l)

end CutAction_d

end InfinitaryCombinatorics.Jensen.MorassTwo
