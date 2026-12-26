import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Unavoidable

/-! # A least input independent of the club

Choose the parameter before fixing a critical tail. The last movable
input can be folded into that parameter, uniformly for every club.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable (e : Extensional M) in
set_predicate UniformFill / uniformFill_m (X G F s μ β i) in M using e :=
  ⟪∃ p ∈ X, ∀ x ∈ β, Unavoidable(X,G,F,s,μ,p,i,x)⟫

variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z


variable (cl : Rd_closed_d X) (fg : M.IsSetFunctionFromTo I G X X)
    (ff : M.IsSetFunctionFromTo I F X X)
    (sx : M.MemberSubset s X) (mx : M.MemberSubset μ X)
include cl fg ff sx mx

theoremₛ unavoidable_enlarge (px : M.mem p X) (ix : M.MemberSubset i X)
    (enlarge : ∀ V, Ra_thull_d X F j q q V → M.MemberSubset i V ∧ M.mem p V)
    (h : Unavoidable (M := M) X G F s μ p i x) :
    Unavoidable (M := M) X G F s μ q j x := by
  rintro D cd K ⟨V,v,t⟩
  haveₛ⟨H,U,u,r⟩ := window_exists Z cl fg ff sx
    (show M.MemberSubset D X from fun _ hx => mx _ (cd.1.1 _ hx)) px ix
  obtain ⟨iv,pv⟩ := enlarge V v
  exact r.mono t (u.2.2.2.2 _ iv pv pv v.2.2.2.1) x (h D cd H ⟨U,u,r⟩)

theoremₛ UniformFill.remove_last (hit : UniformFill (M := M) X G F s μ β i)
    (oi : M.IsOrdinal i) (ix : M.MemberSubset i X)
    (ji : M.mem j i) (last : ∀ y, M.mem y i → ¬ M.mem j y) :
    UniformFill (M := M) X G F s μ β j := by
  haveₛ⟨p,px,fill⟩ := hit
  haveₛ⟨q,qx,pair⟩ := cl.pair_l k px (ix _ ji)
  refine ⟨q,qx,fun x xb => unavoidable_enlarge Z cl fg ff sx mx px ix ?_ (fill x xb)⟩
  intro V v
  obtain ⟨pv,jv⟩ := v.2.2.2.1.2.1.unpair_l k v.2.1 pair
  refine ⟨?_,pv⟩
  intro y yi
  rcases oi.compare_eq_l Z.1 yi ji with eq | yj | jy
  · exact eq.symm ▸ jv
  · exact v.1 _ yj
  · exact (last _ yi jy).elim

theoremₛ UniformFill.anchors (hit : UniformFill (M := M) X G F s μ β i)
    (ix : M.MemberSubset i X) (bx : M.mem β X) (mu : M.mem μ X) :
    ∃ p, M.mem p X ∧ (∀ x, M.mem x β → Unavoidable (M := M) X G F s μ p i x) ∧
      ∀ U, Rd_closed_d U → M.mem p U → M.mem β U ∧ M.mem μ U := by
  haveₛ⟨p,px,fill⟩ := hit
  haveₛ⟨t,tx,tag⟩ := cl.pair_l k bx mu
  haveₛ⟨q,qx,pair⟩ := cl.pair_l k px tx
  exact ⟨q,qx,fun x xb => unavoidable_enlarge Z cl fg ff sx mx px ix
    (fun _ v => ⟨v.1,(v.2.2.2.1.2.1.unpair_l k v.2.1 pair).1⟩) (fill _ xb),
    fun _ c h => c.unpair_l k (c.unpair_l k h pair).2 tag⟩

theoremₛ least_uniform (oc : M.IsOrdinal χ) (cx : M.MemberSubset χ X)
    (start : UniformFill (M := M) X G F s μ β χ)
    (small : ∀ i, (∀ z, ¬ M.mem z i) → ¬ UniformFill (M := M) X G F s μ β i) :
    ∃ i, M.MemberSubset i χ ∧ M.IsLimitOrdinal i ∧ UniformFill (M := M) X G F s μ β i ∧
      ∀ t, M.mem t i → ¬ UniformFill (M := M) X G F s μ β t := by
  haveₛ⟨u,ou,step⟩ := KP.ordinal_successor_l k oc
  obtainₛ P,read := ⟪i ∈ u | UniformFill(X,G,F,s,μ,β,i)⟫
  haveₛ⟨i,ip,least⟩ := KP.mem_minimal_exists_d k
    ⟨χ,(read χ).mpr ⟨step.predecessor_mem,start⟩⟩
  haveₛ⟨iu,hit⟩ := (read i).mp ip
  have oi := ou.mem iu
  have ic : M.MemberSubset i χ :=
    ((step i).mp iu).elim (oc.transitive _) (fun h z zi => (h z).mp zi)
  have prior t (ti : M.mem t i) (a : UniformFill (M := M) X G F s μ β t) :=
    least t ((read t).mpr ⟨ou.transitive i iu _ ti,a⟩) ti
  refine ⟨i,ic,⟨oi,Classical.byContradiction fun no => small i (fun z zi => no ⟨z,zi⟩) hit,
    fun j ji => Classical.byContradiction fun no => ?_⟩,hit,prior⟩
  exact prior j ji (hit.remove_last Z cl fg ff sx mx oi (fun z zi => cx z (ic z zi)) ji
    (fun y yi jy => no ⟨y,yi,jy⟩))

end InfinitaryCombinatorics.DoddJensen.Guessing
