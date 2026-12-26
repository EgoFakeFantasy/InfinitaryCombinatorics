import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Continuity

/-! # The least cofinal input length is a limit

The parameter varies in the minimisation. A last input can therefore
be put into the parameter, leaving a shorter successful row.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (e : Extensional M)

set_predicate Fills / fills_m (X G F s D β i) in M using e :=
  ⟪∃ p ∈ X, ∃ H, WindowHull(X,G,F,s,D,p,i,H) ∧ β ⊆ H⟫

end

variable {X F G s D p q i j U V H K A B z : M.Domain}

variable {β χ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable (cl : Rd_closed_d X) (fg : M.IsSetFunctionFromTo I G X X)
    (ff : M.IsSetFunctionFromTo I F X X)
    (sx : M.MemberSubset s X) (dx : M.MemberSubset D X)
include cl fg ff sx dx

theoremₛ Fills.remove_last (fill : Fills (M := M) X G F s D β i)
    (oi : M.IsOrdinal i) (ix : M.MemberSubset i X)
    (ji : M.mem j i) (last : ∀ y, M.mem y i → ¬ M.mem j y) :
    Fills (M := M) X G F s D β j := by
  haveₛ⟨p,px,_,⟨U,u,h⟩,bh⟩ := fill
  haveₛ⟨q,qx,pair⟩ := cl.pair_l k px (ix _ ji)
  haveₛ⟨K,V,v,t⟩ := window_exists Z cl fg ff sx dx qx
    (show M.MemberSubset j X from fun z h => ix z (oi.transitive _ ji _ h))
  obtain ⟨pv,jv⟩ := v.2.2.2.1.2.1.unpair_l k v.2.1 pair
  have iv : M.MemberSubset i V := by
    intro y yi
    rcases oi.compare_eq_l Z.1 yi ji with eq | yj | jy
    · exact eq.symm ▸ jv
    · exact v.1 _ yj
    · exact (last _ yi jy).elim
  have uv := u.2.2.2.2 V iv pv pv v.2.2.2.1
  exact ⟨q,qx,K,⟨V,v,t⟩,fun z zb => h.mono t uv z (bh z zb)⟩

theoremₛ least_window (oc : M.IsOrdinal χ) (cx : M.MemberSubset χ X)
    (start : Fills (M := M) X G F s D β χ)
    (small : ∀ i, (∀ z, ¬ M.mem z i) → ¬ Fills (M := M) X G F s D β i) :
    ∃ i, M.MemberSubset i χ ∧ M.IsLimitOrdinal i ∧ Fills (M := M) X G F s D β i ∧
      ∀ t, M.mem t i → ¬ Fills (M := M) X G F s D β t := by
  haveₛ⟨u,ou,step⟩ := KP.ordinal_successor_l k oc
  obtainₛ P,read := ⟪i ∈ u | Fills(X,G,F,s,D,β,i)⟫
  haveₛ⟨i,ip,least⟩ := KP.mem_minimal_exists_d k
    ⟨χ,(read χ).mpr ⟨step.predecessor_mem,start⟩⟩
  haveₛ⟨iu,hit⟩ := (read i).mp ip
  have oi := ou.mem iu
  have ic : M.MemberSubset i χ :=
    ((step i).mp iu).elim (oc.transitive _) (fun h z zi => (h z).mp zi)
  have prior t (ti : M.mem t i) (a : Fills (M := M) X G F s D β t) :=
    least t ((read t).mpr ⟨ou.transitive i iu _ ti,a⟩) ti
  refine ⟨i,ic,⟨oi,Classical.byContradiction fun no => small i (fun z zi => no ⟨z,zi⟩) hit,
    fun j ji => Classical.byContradiction fun no => ?_⟩,hit,prior⟩
  exact prior j ji (hit.remove_last Z cl fg ff sx dx oi (fun z zi => cx z (ic z zi)) ji
    (fun y yi jy => no ⟨y,yi,jy⟩))

end InfinitaryCombinatorics.DoddJensen.Guessing
