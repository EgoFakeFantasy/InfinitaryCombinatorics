import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Transport
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Trace

/-! # Comparing windows with possibly different club seeds

In a collapse the higher operation need only commute on the largest
of the small hulls. This suffices for every earlier input.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

theoremₛ Sends.subset (h : Sends M j A B) (hy : ∀ x y, M.mem y B → Rd_entry_d x y j → M.mem x V) :
    M.MemberSubset A V := by
  intro x xa
  haveₛ⟨y,yb,xy⟩ := h x xa
  exact hy _ _ yb xy

theoremₛ Hits.subset (h : Hits M j A B) (hx : ∀ x y, M.mem x A → Rd_entry_d x y j → M.mem y V) :
    M.MemberSubset B V := by
  intro y yb
  haveₛ⟨x,xa,xy⟩ := h y yb
  exact hx _ _ xa xy

/-- The data used to produce all windows up to and including input `l`. -/
structure WindowData (k : M.Models KP) (X G F s D p l : M.Domain) : Prop where
  closed : Rd_closed_d X
  low : M.IsSetFunctionFromTo (kp_pair_l k) G X X
  high : M.IsSetFunctionFromTo (kp_pair_l k) F X X
  small : M.MemberSubset s X
  seeds : M.MemberSubset D X
  param : M.mem p X
  inputs : M.MemberSubset l X

theoremₛ WindowData.window (a : WindowData k X G F s D p l) (il : M.MemberSubset i l) :
    ∃ H, WindowHull (M := M) X G F s D p i H :=
  window_exists Z a.closed a.low a.high a.small a.seeds a.param (fun x h => a.inputs x (il x h))

structure WindowMap (k : M.Models KP) (X G F s p Y R T q l j : M.Domain) : Prop where
  map : Ra_delta_map_d k X Y j
  comm : Ra_comm_d j G R
  link : ∀ W, Ra_thull_d Y T l q q W → Ra_link_d j W F T
  fixed : ∀ x, M.mem x s → Rd_entry_d x x j
  index : ∀ x, M.mem x l → Rd_entry_d x x j
  param : Rd_entry_d p q j

variable (a : WindowData k X G F s D p l) (b : WindowData k Y R T s E q l)
    (m : WindowMap k X G F s p Y R T q l j)
include a b m

theoremₛ WindowMap.upper (il : M.MemberSubset i l)
    (u : Ra_thull_d X F i p p U) (v : Ra_thull_d Y T i q q V) :
    Sends M j U V ∧ Hits M j U V := by
  haveₛ⟨W,w⟩ := ra_thull_exists_l Z b.closed b.high b.inputs b.param b.param
  have sub := high_mono v w il w.2.1
  exact high_transport Z m.map a.closed a.high b.high u v
    (fun x y r t xy yv => m.link W w x y r t xy (sub _ yv))
    (fun x xi => m.index _ (il _ xi)) m.param

theoremₛ WindowMap.compare (il : M.MemberSubset i l)
    (h : WindowHull (M := M) X G F s D p i H) (t : WindowHull (M := M) Y R T s E q i K)
    (de : Sends M j D E) : Sends M j H K ∧ (Hits M j D E → Hits M j H K) := by
  haveₛ⟨U,u,h⟩ := h
  haveₛ⟨V,v,t⟩ := t
  haveₛ⟨up,down⟩ := m.upper Z a b il u v
  have link : Ra_link_d j K G R := fun x y r z xy _ => m.comm x y r z xy
  have push : Sends M j H K := by
    apply to_hull Z m.map a.closed b.low t.2.2.2.1 link
    intro A cl ha
    exact h.2.2.2.2 A (fun x xs => ha x x (t.1 _ xs) (m.fixed _ xs))
      ((de.weaken t.2.1).subset ha) ((up.weaken t.2.2.1).subset ha) cl
  refine ⟨push,fun back => from_hull Z m.map a.low h.2.2.2.1 link push ?_⟩
  intro A cl ha
  exact t.2.2.2.2 A (fun x xs => ha x x (h.1 _ xs) (m.fixed _ xs))
    ((back.weaken h.2.1).subset ha) ((down.weaken h.2.2.1).subset ha) cl

end InfinitaryCombinatorics.DoddJensen.Guessing
