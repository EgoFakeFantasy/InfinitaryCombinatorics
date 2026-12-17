import StemAgreement
import AntiDifferent
import EventuallyDifferentValues

/-! Simultaneous witnesses for each small family, first at the
cofinality of any suitable length and then at the continuum. -/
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

open EventuallyDifferent

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TwoWays_d / twoWays_m (w c) in M using I :=
  ⟪∀ μ ∈ c, ∀ X, Formula.satisfies_cardinalLessOrEqual_iff(X,μ) →
    (∀ f ∈ X, Formula.satisfies_isFunctionFromTo_iff(f,w,w)) →
    avoids_sat_l(w,X) ∧ ∃ g, Formula.satisfies_isFunctionFromTo_iff(g,w,w) ∧
      ∀ f ∈ X, matches_sat_l(w,g,f)⟫

/-- The first real comes from the promises of the forcing. The second
uses only the supply of large digits. Both use the same intermediate
extension for all the members of X. -/
theoremₛ two_ways (spec : Definable.IsCCC.{u} (formula C R)) (high : HighFactor.{u} C R)
    (hw : M.IsOmega ω) (it : iter) (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (nat : (later).IsOmega (e ω)) {ν} (cof : (later).IsCofinality (pairing ez) ν (e γ))
    (avoid : ∀ {α B T}, M.IsLimitOrdinal γ → M.mem α γ → Entry_d M α B F → Entry_d M α T K →
      ∀ {j}, PrefixMap Z B T D V U j →
      ∃ d, (later).IsSetFunctionFromTo (pairing ez) d (e ω) (e ω) ∧ ∀ f,
        (later).IsSetFunctionFromTo (pairing ez) (j f) (e ω) (e ω) →
        ∃ n, n ∈ e ω ∧ ∀ k, k ∈ e ω → n ∈ k →
          ∀ x y, Entry_d (later) k x (j f) → Entry_d (later) k y d → x ≠ y) :
    TwoWays_d (pairing ez) (e ω) ν := by
  obtain_dep ⟨_,seq⟩ := hc.hasCofinalSequence
  have lim := seq.isLimitOrdinal
  intro μ lt X size family
  obtain_dep ⟨α,B,T,ha,hb,hr,j,h,old⟩ := Definable.baire_prefix Z spec hw it hc large
    hd hv gen ez e chk full inj cof lt size family
  constructor
  · obtain_dep ⟨d,fn,all⟩ := avoid lim ha hb hr h
    refine ⟨d,fn,fun f hf => ?_⟩
    obtain ⟨y,rfl⟩ := old f hf
    exact all y (family _ hf)
  obtain_dep ⟨η,sat,H,sub,gen'⟩ := factor_after_for Z hw spec.toOrdered it lim ha hb hr hd hv gen h
  obtain_dep ⟨w,wn,pos⟩ := (formula_iff h.zfc C R η).mp sat
  have eq := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nat
  rw [← eq] at family ⊢
  obtain_dep ⟨g,fn,all⟩ := adds_matches h.zfc ez wn pos (high _ h.zfc wn) j h.injective h.full sub gen'
  refine ⟨g,fn,fun f hf => ?_⟩
  obtain ⟨y,rfl⟩ := old f hf
  exact all y (reflect_graph h.zfc ez j h.injective h.full (family _ hf))

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Difference_d / difference_m () bound in M using I :=
  ⟪∃ w k c P, Values.baseValues_sat_l(w,k,c,P) ∧ Values.domLeast_sat_l(w,c) ∧
    Values.reapLeast_sat_l(w,c) ∧ twoWays_sat_l(w,c)⟫

noncomputable def difference : Sentence := ⟨difference_m,difference_m_freeClosed⟩

theoremₛ difference_generic (spec : Definable.IsCCC.{u} (formula C R))
    (high : HighFactor.{u} C R) (sized : RealSized.{u} (formula C R))
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ground : GroundCH_d pairs ω κ γ P) (it : iter)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (avoid : ∀ {α B T}, M.IsLimitOrdinal γ → M.mem α γ → Entry_d M α B F → Entry_d M α T K →
      ∀ (ez : (later).Models ZFC) {j}, PrefixMap Z B T D V U j → ∀ {v}, (later).IsOmega v →
      ∃ d, (later).IsSetFunctionFromTo (pairing ez) d v v ∧ ∀ f,
        (later).IsSetFunctionFromTo (pairing ez) (j f) v v →
        ∃ n, n ∈ v ∧ ∀ k, k ∈ v → n ∈ k →
          ∀ x y, Entry_d (later) k x (j f) → Entry_d (later) k y d → x ≠ y)
    (η : Env (later) 0) : Formula.satisfies η difference_m := by
  obtain ⟨wk,kg,_,_,reg⟩ := successor_facts Z ground.1 ground.2.1 ground.2.2.1
  have wg := ground.2.2.1.1.transitive κ kg ω wk
  obtain_dep ⟨ez,e,Q,chk,full,inj,regular,base,dom,reap⟩ :=
    final_values Z spec high sized enum onto ground it hd hv gen
  refine (difference_sat_l (pairing ez) ez.1 η).mpr ⟨e ω,e κ,e γ,Q,base,dom,reap,?_⟩
  apply two_ways Z spec high ground.1 it reg wg hd hv gen ez e chk full inj base.1 regular
  intro _ _ _ lim ha hb hr _ h
  exact avoid lim ha hb hr ez h base.1

theoremₛ ed_difference : Definable.Result.{u} EventuallyDifferent.formula difference false := by
  intro G z enum onto ω κ γ P δ b F K D V ch it hd hv U gen η
  refine difference_generic z EventuallyDifferent.chain diff_factor EventuallyDifferent.realSized
    enum onto ch it hd hv gen ?_ η
  intro _ _ _ lim ha hb hr ez _ h _ nat
  exact EventuallyDifferent.avoids_prefix z ch.1 it lim ha hb hr hd hv gen ez h nat

theoremₛ anti_difference : Definable.Result.{u} AntiLocalization.formula difference false := by
  intro G z enum onto ω κ γ P δ b F K D V ch it hd hv U gen η
  refine difference_generic z AntiLocalization.chain anti_factor AntiLocalization.realSized
    enum onto ch it hd hv gen ?_ η
  intro _ _ _ lim ha hb hr ez _ h _ nat
  exact AntiLocalization.avoids_prefix z ch.1 it lim ha hb hr hd hv gen ez h nat

end Stem

end InfinitaryCombinatorics.CountableSupport
