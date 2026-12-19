import MorassWitness

/-! # Why the recorded reduction is exact

The smaller hull maps into the ambient witness by downward
closure. Conversely the lower recovery test puts every visible
point of the reduced carrier in the image of the smaller hull.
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

namespace Witness
variable (lit : Witness Z ω T A κ β U L B W E s p i X Q)
include lit

theoremₛ trace_image (l : Level_d A V N D R F) (seg : Seg_d R F r)
    (qf : Finite_d (pairs Z) ω q) (kq : M.mem κ q)
    (h : Hull_d V D r κ q q H) (g : Hull_d V D r i q q J)
    (carry : CarriesReduction_d U H q X)
    (low : ∀ G f, Mc_iso_d H G f → M.TransitiveSet G → (G = V ∨ M.mem G V) →
      ∀ ζ C, Layer_d (pairs Z) ω ζ G C → M.mem ζ β) :
    VisibleReduction_d X H J := by
  have top := lit.top
  have arc := top.arc
  have cl := h.2.1.2.2.2
  obtain ⟨G,C,D',R',F',t,f,b,gv,ts,red⟩ := arc.hierarchy.collapse l seg h.1 cl.1 cl.2
  have dst := arc.good b
  have iso := red.sy.iso
  obtain ⟨ζ,v⟩ := (arc.read.mp b).2.1
  have zb := low G f iso dst.tr gv ζ C v
  have gu := layer_inside v arc top.loc.1 top.loc.2.1 zb
  obtain ⟨m,cp⟩ := copy_ex Z iso h.2.1.2.1
  obtain ⟨gx,mx⟩ := carry G gu f m dst.tr iso cp
  have cc : Condensed Z ω V D R r κ q H κ G D' R' t m f :=
    ⟨(arc.good l).toBasis.cut seg.1,dst.toBasis.cut ts.1,top.base.lim,sub_id _,h,
      fun _ a _ => a,red.sy,red.base,dst.tr,cp⟩
  have kg := (iso.function.bound_l (cc.mark (h.2.1.2.1 _ kq))).2
  have kz := ((v.stage arc.hw).2.2.2 _).mpr ⟨kg,top.base.ord⟩
  have zx := carrier_index arc.hw v lit.floor gu gx
  have recov := (lit.lower zb zx kz v b).recover lit.sub
  have ik := top.base.ord.transitive _ lit.ik
  obtain ⟨P,c,d⟩ := (cc.mirror (projects_all ..)).copy_hull Z (cc.id.sub ik).copy
    cp cp g (g.seed_mono h ik) cc.dst.base.shut cc.dst.top.shut
  obtain ⟨cd,cf⟩ := arc.hierarchy.down b top.loc.1 gu lit.h.1.1 lit.h.1.2.1.2.2.2.1 gx
  have px := d.2.2 X ⟨lit.h.1.2.1.1,mx,mx,cd,cf.mono ts.1⟩
  refine (visible_reduction_iff Z iso dst.tr).mpr ⟨gx,?_⟩
  intro x y e
  refine (c.at_edge iso e).trans ⟨px y,?_⟩
  exact recov _ ts m (cp.finite Z arc.hw iso qf) (cp.right iso) mx G P cc.gen d y
    (iso.function.bound_l e).2

end Witness

end InfinitaryCombinatorics.Jensen.Morass
