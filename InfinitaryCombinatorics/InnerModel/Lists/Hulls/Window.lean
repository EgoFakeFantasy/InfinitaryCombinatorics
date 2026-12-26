import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestPullback

/-! # Two successive hull operations

Take the higher hull of the moving initial segment with a parameter.
Only after that add the fixed seeds and close under the lower
operation. The higher witnesses needed to recompute an earlier row
then belong to every later row.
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

set_predicate LowerHull / lowerHull_m (X G s D U H) in M using e :=
  ⟪s ⊆ H ∧ D ⊆ H ∧ U ⊆ H ∧ Ra_tclosed_d(X,G,H) ∧
    ∀ K, s ⊆ K → D ⊆ K → U ⊆ K → Ra_tclosed_d(X,G,K) → H ⊆ K⟫

set_predicate WindowHull / windowHull_m (X G F s D p i H) in M using e :=
  ⟪∃ U, Ra_thull_d(X,F,i,p,p,U) ∧ LowerHull(X,G,s,D,U,H)⟫

end

variable {X F G s D p q i j U V H K A B z : M.Domain}

theoremₛ high_mono (u : Ra_thull_d X F i p p U) (v : Ra_thull_d X F j q q V)
    (ij : M.MemberSubset i j) (pv : M.mem p V) : M.MemberSubset U V :=
  u.2.2.2.2 V (fun a h => v.1 _ (ij a h)) pv pv v.2.2.2.1

theoremₛ LowerHull.mono (h : LowerHull (M := M) X G s D U H)
    (t : LowerHull (M := M) X G s D V K) (uv : M.MemberSubset U V) : M.MemberSubset H K :=
  h.2.2.2.2 K t.1 t.2.1 (fun x hx => t.2.2.1 _ (uv x hx)) t.2.2.2.1

theoremₛ WindowHull.mono (h : WindowHull (M := M) X G F s D p i H)
    (t : WindowHull (M := M) X G F s D p j K) (ij : M.MemberSubset i j) : M.MemberSubset H K := by
  haveₛ⟨_,u,h⟩ := h
  haveₛ⟨_,v,t⟩ := t
  exact h.mono t (high_mono u v ij v.2.1)

theoremₛ WindowHull.closed (h : WindowHull (M := M) X G F s D p i H) :
    Ra_tclosed_d X G H := by
  haveₛ⟨_,_,h⟩ := h
  exact h.2.2.2.1

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

include Z in
theoremₛ WindowHull.unique (h : WindowHull (M := M) X G F s D p i H)
    (t : WindowHull (M := M) X G F s D p i K) : H = K :=
  Z.1.eq_of_same_members H K fun x =>
    ⟨h.mono t (fun _ a => a) x,t.mono h (fun _ a => a) x⟩

theoremₛ lower_exists (cl : Rd_closed_d X) (fg : M.IsSetFunctionFromTo I G X X)
    (sx : M.MemberSubset s X) (dx : M.MemberSubset D X) (ux : M.MemberSubset U X)
    (pu : M.mem p U) : ∃ H, LowerHull (M := M) X G s D U H := by
  obtainₛ E,eq := ⟪x ∈ X | x ∈ s ∨ x ∈ D ∨ x ∈ U⟫
  haveₛ⟨H,eh,_,_,hc,least⟩ := ra_thull_exists_l Z cl fg
    (show M.MemberSubset E X from fun t h => ((eq t).mp h).1) (ux _ pu) (ux _ pu)
  refine ⟨H,fun x xs => eh _ ((eq x).mpr ⟨sx _ xs,.inl xs⟩),
    fun x xd => eh _ ((eq x).mpr ⟨dx _ xd,.inr (.inl xd)⟩),
    fun x xu => eh _ ((eq x).mpr ⟨ux _ xu,.inr (.inr xu)⟩),hc,?_⟩
  intro K sk dk uk ck
  apply least K _ (uk _ pu) (uk _ pu) ck
  intro z ze
  exact ((eq z).mp ze).2.elim (sk z) (fun h => h.elim (dk z) (uk z))

theoremₛ window_exists (cl : Rd_closed_d X)
    (fg : M.IsSetFunctionFromTo I G X X) (ff : M.IsSetFunctionFromTo I F X X)
    (sx : M.MemberSubset s X) (dx : M.MemberSubset D X) (px : M.mem p X)
    (ix : M.MemberSubset i X) : ∃ H, WindowHull (M := M) X G F s D p i H := by
  haveₛ⟨U,u⟩ := ra_thull_exists_l Z cl ff ix px px
  haveₛ⟨H,h⟩ := lower_exists Z cl fg sx dx u.2.2.2.1.1 u.2.1
  exact ⟨H,U,u,h⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
