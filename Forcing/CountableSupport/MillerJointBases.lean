import MillerPBaseForced
import MillerMadValues

/-! Keep an old P-point base and an old simultaneous splitting family
in the very same extension as the diagonal MAD. The base quantifies
over new countable subfamilies and the splitter over new sequences. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Values
open Mad
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate SmallBases_d / smallBases_m (w k) in M using I :=
  ⟪(∃ X, Formula.satisfies_cardinalLessOrEqual_iff(X,k) ∧ pBase_sat_l(w,X)) ∧
    (∃ Y, Formula.satisfies_cardinalLessOrEqual_iff(Y,k) ∧ omegaSplit_sat_l(w,Y))⟫

set_predicate MillerJoint_d / millerJoint_m () bound in M using I :=
  ⟪∃ w k g Q, baseValues_sat_l(w,k,g,Q) ∧ unbLeast_sat_l(w,k) ∧
    splitLeast_sat_l(w,k) ∧ domLeast_sat_l(w,g) ∧ reapLeast_sat_l(w,k) ∧
    madLeast_sat_l(w,k) ∧ smallBases_sat_l(w,k) ∧
    ∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) ∧ diagonalMad_sat_l(w,A)⟫

set_predicate MillerJointForced_d / millerJointForced_m () bound in M using I :=
  ⟪∀ ω κ γ P b δ F K D V, groundCH_sat_l(ω,κ,γ,P) →
    millerHistory_sat_l(ω,b,δ,F,K) → entry_sat_l(γ,D,F) → entry_sat_l(γ,V,K) →
    force_all_anchor_sat_l[⟨millerJoint_m, millerJoint_m_freeClosed⟩] (rowₛ[],D,V,D)⟫
end

noncomputable def millerJoint : Sentence := ⟨millerJoint_m, millerJoint_m_freeClosed⟩
noncomputable def millerJointForced : Sentence :=
  ⟨millerJointForced_m, millerJointForced_m_freeClosed⟩

theoremₛ miller_joint_generic {ω κ γ P A b δ F K D V} {ρ : Env M 0}
    (ground : GroundCH_d pairs ω κ γ P) (fam : DiagonalMad_d pairs ω A)
    (it : Row_iteration_d pairs true ω b (successor (Definable.nameSchema Miller.formula)) ρ δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K)
    {U} (gen : Generic_d M D V D U) (η : Env (extension_l M zf D V D U) 0) :
    Formula.satisfies η millerJoint_m := by
  obtain ⟨hw,one,two,power,ch⟩ := ground
  obtain_dep ⟨ez,e,chk,full,inj,nat,first,_⟩ :=
    Miller.omega_two Z hw one two power ch it hd hv gen
  let N := extension_l M zf D V D U
  have mad := miller_mad_generic Z (κ := κ) (P := P) ⟨hw,one,two,power,ch⟩ (A := A) fam it hd hv gen η
  obtain_dep ⟨w,k,g,Q,base,ub,split,dom,reap,least,diag⟩ :=
    (millerMad_sat_l (pairing ez) ez.1 η).mp mad
  have eq := Structure.IsOmega.eq_l ez.1 base.1 nat
  subst w
  have hk : k = e κ := by
    have h : N.IsHartogsNumber (pairing ez) k (e ω) := base.2.1
    apply ez.1.eq_of_same_members
    intro i
    exact ⟨fun hi => (first.2 i (h.1.mem hi)).mpr ((h.2 i (h.1.mem hi)).mp hi),
      fun hi => (h.2 i (first.1.mem hi)).mpr ((first.2 i (first.1.mem hi)).mp hi)⟩
  subst k
  obtain_dep ⟨X,sub,pbase⟩ := PPoint.of_ch Z hw one power ch
  have kept := miller_preserves_pbase Z hw pbase it hd hv gen ez e chk
  obtain_dep ⟨_,j,cj,rows⟩ :=
    miller_preserves_splitting Z hw it (omega_split_power Z hw power) hd hv gen
  have unique : j = e := by
    funext a
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf (it.1.stages γ D V hd hv).base a
    exact qval_unique_l (cj a s cs) (chk a s cs)
  rw [unique] at rows
  obtain_dep ⟨r,hr⟩ := ch.2.symm zf pairs
  obtain_dep ⟨i,hi⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨t,ht⟩ := ZF.exists_compositionInjection zf pairs hi hr.1
  exact (millerJoint_sat_l (pairing ez) ez.1 η).mpr
    ⟨e ω,e κ,g,Q,base,ub,split,dom,reap,least,
      ⟨⟨e X,⟨e t,image_injection_l e inj full ht⟩,kept⟩,
        e P,⟨e r,image_injection_l e inj full hr.1⟩,rows⟩,diag⟩

theoremₛ derives_millerJointForced : Derives ZFC millerJointForced := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (millerJointForced_sat_l (pairing z) z.1 η).mpr
  intro ω κ γ P b δ F K D V ground history hd hv p hp nz
  obtain_dep ⟨A,fam⟩ := one_hit_of_ch z ground.1 ground.2.1 ground.2.2.2.1 ground.2.2.2.2
  have it := read_history z history
  have row := it.1.stages γ D V hd hv
  apply forces_countable_l row.order (ZFC.models_zf_l z) enum onto millerJoint_m
    millerJoint_m_freeClosed _ (fun i => Fin.elim0 i) hp nz
  intro U gen _ ξ _
  exact miller_joint_generic z ground (A := A) fam it hd hv gen ξ

theoremₛ miller_joint_model : ∃ N : Structure.{1}, N.Models (withSentence millerJoint) := by
  obtain_dep ⟨G,z,count,w,k,g,P,data⟩ := ch_ground
  obtain_dep ⟨enum,onto⟩ := count
  obtain_dep ⟨A,fam⟩ := one_hit_of_ch z data.1 data.2.1 data.2.2.2.1 data.2.2.2.2
  obtain_dep ⟨δ,b,F,K,D,V,_,it,hd,hv⟩ := Miller.iteration z data.1 data.2.2.1.1
  have st := it.1.stages g D V hd hv
  obtain_dep ⟨U,gen,_⟩ := internal_generic_l st.order enum onto st.base
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l z)) D (eq ▸ st.base))
  let N := extension_l G (ZFC.models_zf_l z) D V D U
  have nz := preserves_zfc_l st.order z gen
  refine ⟨N,nz.1,fun s hs => ?_⟩
  rcases hs with h | rfl
  · exact nz.2 s h
  rw [Structure.satisfiesSentence_iff]
  exact fun f => miller_joint_generic z data (A := A) fam it hd hv gen ⟨Fin.elim0,f⟩

end Values
end InfinitaryCombinatorics.CountableSupport
