import HechlerSentence
import FiniteDensity

/-! The continuum in the finite-support Hechler model. CH is used by
the prefix density bound. The two minima still follow from the
unconditional cofinality computation. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω δ F K γ D V b α B R : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

open Stem

/-- Hechler and eventually different forcing have the same space of
conditions. The estimate is uniform in the extension test. -/
theoremₛ Stem.natural_sized (R : BinarySchema 1) : RealSized.{u} (Stem.formula natStemTest R) := by
  intro N z η sat w P k hw power inf cap
  obtain_dep ⟨a,ha,pos⟩ := (Stem.formula_iff z natStemTest R η).mp sat
  have eq := Structure.IsOmega.eq_l z.1 ha hw
  subst a
  have h := ZFC.models_zf_l z
  obtain_dep ⟨S,space,count⟩ := ZF.fseq_countable_space_l (pairing z) h hw (X := w)
    (ZF.exists_inclusionInjection h (pairing z) (fun _ hx => hx))
  apply Stem.size_bound z hw power inf cap pos count
  intro s F ok
  have data := (nat_read z w s F).mp ok
  exact ⟨(space s).mpr data.1,data.2⟩

theoremₛ Hechler.realSized : RealSized.{u} Hechler.formula := Stem.natural_sized domTest
theoremₛ EventuallyDifferent.realSized : RealSized.{u} EventuallyDifferent.formula :=
  Stem.natural_sized diffTest

namespace Hechler
variable {κ P : M.Domain}
local_alias "iter" => Row_iteration_d pairs false ω b (successor (Definable.nameSchema formula))
  (Definable.nilEnv ω) δ F K

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Terminal_d / terminal_m () bound in M using I :=
  ⟪∃ w k c P, Values.baseValues_sat_l(w,k,c,P) ∧ Values.unbLeast_sat_l(w,c) ∧
    Values.domLeast_sat_l(w,c)⟫

noncomputable def terminal : Sentence := ⟨terminal_m,terminal_m_freeClosed⟩

theoremₛ terminal_generic (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ground : GroundCH_d pairs ω κ γ P) (it : iter)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (η : Env (later) 0) : Formula.satisfies η terminal_m := by
  obtain ⟨wk,kg,_,_,reg⟩ := successor_facts Z ground.1 ground.2.1 ground.2.2.1
  have wg := ground.2.2.1.1.transitive κ kg ω wk
  obtain_dep ⟨ez,e,chk,full,inj,nat,both⟩ := exact_values Z ground.1 it reg wg hd hv gen
  obtain ⟨first,second,regular⟩ :=
    Values.checked_successors Z chain ground.1 ground.2.1 ground.2.2.1 it hd hv gen ez e chk full inj nat
  obtain ⟨ub,dom⟩ := both _ regular
  obtain_dep ⟨Q,py⟩ := ZF.exists_powerSet (ZFC.models_zf_l ez) (e ω)
  have size := finite_continuum Z chain realSized enum onto ground it hd hv gen ez e chk full inj nat py dom
  exact (terminal_sat_l (pairing ez) ez.1 η).mpr ⟨e ω,e κ,e γ,Q,⟨nat,first,second,py,size⟩,
    ub,dom⟩


end Hechler

end InfinitaryCombinatorics.CountableSupport
