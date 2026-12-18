import AntiSize
import ReapingSentence
import ChainResult

/-! The cofinality lower bounds meet the density upper bound
in both finite support extensions of a CH ground. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω δ F K γ D V b α B : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

namespace Stem
variable {κ P cf : M.Domain} {C R : BinarySchema 1}
local_alias "iter" => Row_iteration_d pairs false ω b (successor (Definable.nameSchema (formula C R)))
  (Definable.nilEnv ω) δ F K

/-- All infinite subsets suffice. A splitter for this family would split
ω, hence be infinite itself and have to split itself. -/
theoremₛ reap_ceiling {Q ν : M.Domain} (hw : M.IsOmega ω) (power : M.IsPowerSetOf Q ω)
    (card : M.IsCardinal pairs ν) (upper : M.CardinalLessOrEqual pairs Q ν)
    (small : ∀ μ X, M.mem μ ν → M.CardinalLessOrEqual pairs X μ → ¬ ReapingFamily M ω X) :
    Values.ReapLeast_d pairs ω ν := by
  obtainₛ A, law := ⟪x ∈ Q | infiniteReal_sat_l(ω,x)⟫
  obtain_dep ⟨i,hi⟩ := ZF.exists_inclusionInjection zf pairs
    (show M.MemberSubset A Q from fun x hx => ((law x).mp hx).1)
  obtain_dep ⟨j,hj⟩ := upper
  refine ⟨card,⟨A,ZF.exists_compositionInjection zf pairs hi hj,
    (fun x hx => ((law x).mp hx).2),?_⟩,fun μ lt X => small μ X lt⟩
  intro X sub
  have large := infinite_omega hw
  have wa := (law ω).mpr ⟨(power ω).mpr large.1,large⟩
  by_cases cut : Split_d M ω ω X
  · have inf : InfiniteReal_d M ω X := by
      refine ⟨sub,fun n hn => ?_⟩
      obtain_dep ⟨a,_,na,ax⟩ := (cut n hn).1
      exact ⟨a,ax,na⟩
    refine ⟨X,(law X).mpr ⟨(power X).mpr sub,inf⟩,fun wrong => ?_⟩
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    obtain_dep ⟨a,ax,_,no⟩ := (wrong o ho).2
    exact no ax
  exact ⟨ω,wa,cut⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Terminal_d / terminal_m () bound in M using I :=
  ⟪∃ w k c P, Values.baseValues_sat_l(w,k,c,P) ∧ Values.domLeast_sat_l(w,c) ∧
    Values.reapLeast_sat_l(w,c)⟫

noncomputable def terminal : Sentence := ⟨terminal_m,terminal_m_freeClosed⟩

theoremₛ final_values (spec : Definable.IsCCC.{u} (formula C R))
    (high : HighFactor.{u} C R) (sized : RealSized.{u} (formula C R))
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ground : GroundCH_d pairs ω κ γ P) (it : iter)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain) (Q : (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsRegularCardinal (pairing ez) (e γ) ∧
      Values.BaseValues_d (pairing ez) (e ω) (e κ) (e γ) Q ∧
      Values.DomLeast_d (pairing ez) (e ω) (e γ) ∧ Values.ReapLeast_d (pairing ez) (e ω) (e γ) := by
  obtain ⟨wk,kg,_,_,reg⟩ := successor_facts Z ground.1 ground.2.1 ground.2.2.1
  have wg := ground.2.2.1.1.transitive κ kg ω wk
  have st := it.1.stages γ D V hd hv
  have ez := preserves_zfc_l st.order Z gen
  have zn := ZFC.models_zf_l ez
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward p b gp st.base (st.top p (gen.proper p gp).1)
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l st.order zf gen gb
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP zn) ground.1
  obtain ⟨first,second,regular⟩ :=
    Values.checked_successors Z spec ground.1 ground.2.1 ground.2.2.1 it hd hv gen ez e chk full inj nat
  obtain ⟨domlow,reaplow⟩ := lower Z spec high ground.1 it reg wg hd hv gen ez e chk full inj nat regular
  obtain_dep ⟨Q,py⟩ := ZF.exists_powerSet zn (e ω)
  have upper := finite_upper Z spec sized enum onto ground it hd hv gen ez e chk full inj nat py
  have ⟨dom,size⟩ := exact_dc ez nat py regular.1 domlow upper
  exact ⟨ez,e,Q,chk,full,inj,regular,⟨nat,first,second,py,size⟩,
    dom,reap_ceiling ez nat py regular.1 upper reaplow⟩

theoremₛ terminal_generic (spec : Definable.IsCCC.{u} (formula C R))
    (high : HighFactor.{u} C R) (sized : RealSized.{u} (formula C R))
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ground : GroundCH_d pairs ω κ γ P) (it : iter)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (η : Env (later) 0) : Formula.satisfies η terminal_m := by
  obtain_dep ⟨ez,e,Q,_,_,_,_,values⟩ :=
    final_values Z spec high sized enum onto ground it hd hv gen
  exact (terminal_sat_l (pairing ez) ez.1 η).mpr ⟨e ω,e κ,e γ,Q,values⟩

theoremₛ result (spec : Definable.IsCCC.{u} (formula C R))
    (high : HighFactor.{u} C R) (sized : RealSized.{u} (formula C R)) :
    Definable.Result.{u} (formula C R) terminal false := by
  intro G z enum onto ω κ γ P δ b F K D V ch it hd hv U gen
  exact terminal_generic z spec high sized enum onto ch it hd hv gen

theoremₛ diff_result : Definable.Result.{u} EventuallyDifferent.formula terminal false :=
  result EventuallyDifferent.chain diff_factor EventuallyDifferent.realSized

theoremₛ anti_result : Definable.Result.{u} AntiLocalization.formula terminal false :=
  result AntiLocalization.chain anti_factor AntiLocalization.realSized

end Stem

end InfinitaryCombinatorics.CountableSupport
