import Formalizations.CHBracket.RowRealCodes

/-!
# Decoding each real with the terminal filter

The argument uses the same set of conditions G to read all earlier
codes. The row containing a name need not be recovered from its code.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

set_predicate Decode_d / decode_m (w G X t) in S :=
  ⟪∀ i ∈ w, i ∈ X ↔ ∃ p ∈ G, entry_sat_l(p,i,t)⟫

namespace Run
variable {κ : S.Domain} (P : Run S κ)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))
variable {D V : S.Domain} {U : S.Domain → Prop}
local notation "late" => P.ext D V U
variable (lt : Inaccessible_d (pairing P.z) κ) (h : P.Row κ D V)
    (gen : Generic_d S D V D U)
    {e : S.Domain → (P.ext D V U).Domain} (m : P.Ground D V U e)
include lt h gen m

theorem early_name {X : (late).Domain} (sub : (late).MemberSubset X (e P.ω)) :
    ∃ i B R r, S.mem i κ ∧ P.Row i B R ∧ Name_d S B r ∧ Qval_d S D V D U r X := by
  obtain ⟨_,f,checks,_,_,read⟩ := P.reads h lt.2.1 (P.omega_lt lt) gen
  obtain ⟨s,c,_,_⟩ := zf_check_l S (ZFC.models_zf_l P.z) (P.stable h).1.base P.ω
  have eq := qval_unique_l (checks _ _ c) (m.checks _ _ c)
  obtain ⟨i,B,R,r,a,b,v,_,n,w⟩ := read X (eq.symm ▸ sub)
  exact ⟨i,B,R,r,a,⟨b,v⟩,n,w⟩

theorem decode_real {G X : (late).Domain} {C} (stock : P.RealCodes C)
    (filter : ∀ y, y ∈ G ↔ ∃ p, U p ∧ e p = y) (sub : (late).MemberSubset X (e P.ω)) :
    ∃ t, S.mem t C ∧ Decode_d (S := late) (e P.ω) G X (e t) := by
  have z := ZFC.models_zf_l P.z
  obtain ⟨i,B,R,r,a,l,n,v⟩ := P.early_name lt h gen m sub
  obtain ⟨E,T,reps,prod,all⟩ := stock i B R a l
  obtain ⟨t,u,tr⟩ := trace_exists P.z prod B R P.b r
  have O := (P.stable l).1.order
  obtain ⟨j,pre⟩ := prefix_model P.z O (P.stable h).1.order
    (P.linked l h (P.ordinal.transitive.memberSubset a)) gen
  obtain ⟨f,start⟩ := P.ground l pre.generic
  obtain ⟨x,hx⟩ := name_value_l (R := R) (z := B) (U := fun p => S.mem p B ∧ U p) n
  have eq := qval_unique_l (pre.names _ _ hx) v
  obtain ⟨_,_,d⟩ := Reps_d.basis P.z reps
  have edge := image_entry_iff_l e m.inj m.full (KP.exists_pair (ZF.modelsKP z)) m.zfc.1
  refine ⟨t,all t u,fun k hk => ?_⟩
  obtain ⟨b,bw,rfl⟩ := (m.full P.ω k).mp hk
  have mem : e b ∈ X ↔ f b ∈ x := by
    rw [← P.commute l pre m start b,← eq]
    exact image_member_l j pre.injective pre.full
  refine mem.trans ((trace_truth P.z O pre.generic (P.base l pre.generic) d.2.2
    tr f start.checks hx bw).trans ?_)
  constructor
  · rintro ⟨p,gp,_,entry⟩
    exact ⟨e p,(filter _).mpr ⟨p,gp.2,rfl⟩,(edge p b t).mp entry⟩
  · rintro ⟨y,gy,entry⟩
    obtain ⟨p,gp,rfl⟩ := (filter y).mp gy
    have pt := (edge p b t).mpr entry
    obtain ⟨s,kp',st⟩ := pt
    obtain ⟨q,qe,_,_,kq⟩ := (prod s).mp (u s st)
    have pe := (kpair_injective_l S kq kp').1 ▸ qe
    exact ⟨p,⟨reps.1 p pe,gp⟩,pe,s,kp',st⟩

end Run
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
