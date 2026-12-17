import BinaryReal
import BoundSentence
import FreshRows
import Density
import ClassicalModels

/-! Exact simultaneous values 𝔟 = 𝔡 = 𝔰 = ℵ₁ < 𝔠 = ℵ₂ after ω₂ Sacks or Silver stages over CH. -/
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

/-- A small pointwise cofinal family decides all three minima in the
same model. The splitting upper bound uses the interval construction. -/
theoremₛ bds_of_cofinal {W κ} (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω)
    (size : M.CardinalLessOrEqual pairs W κ) (cof : Bounding.Cofinal_d pairs ω W) :
    LeastSize pairs κ (UnboundedFamily pairs ω) ∧ LeastSize pairs κ (DominatingFamily pairs ω) ∧
    LeastSize pairs κ (SplittingFamily M ω) := by
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  have upper : CofinalBounds pairs ω κ := by
    refine ⟨W,size,cof.1,?_⟩
    intro f hf
    obtain_dep ⟨g,hg,fg⟩ := cof.2 f hf
    exact ⟨g,hg,o,ho,fun i _ _ => fg i⟩
  have card := one.isCardinal zf pairs
  obtain ⟨ub,dom⟩ := exact_bd Z hw card (countable_bounds Z hw one) upper
  obtain_dep ⟨S,small,split⟩ := splitting_upper Z hw one.1 upper
  refine ⟨ub,dom,card,⟨S,small,split⟩,?_⟩
  rintro μ lt A ⟨f,hf⟩
  obtain_dep ⟨g,hg⟩ := (one.2 μ (one.1.mem lt)).mp lt
  exact (Mathias.countable_unsplit Z hw (ZF.exists_compositionInjection zf pairs hf hg)).not_splitting

namespace BinaryTree

variable (L : BinarySchema 1)
local_alias "iter" => Row_iteration_d pairs true ω b (successor (Definable.nameSchema (TreeFactor.formula L)))
  (Definable.nilEnv ω) δ F K

theoremₛ fresh_at (top : TreeFactor.Full.{u} L) (spec : Presents.{u} L) (hw : M.IsOmega ω)
    (it : iter) (lim : M.IsLimitOrdinal γ) (ha : M.mem α γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) {j} (h : PrefixMap Z B R D V U j)
    {v : (later).Domain} (nat : (later).IsOmega v) :
    ∃ g, (later).IsSetFunctionFromTo (pairing ez) g v v ∧ ∀ y, j y ≠ g := by
  obtain_dep ⟨η,sat,H,sub,g⟩ := factor_after Z hw (TreeFactor.ordered L top)
    it lim ha hb hr hd hv gen h
  obtain_dep ⟨w,_,_,wn,pos⟩ := spec _ h.zfc η sat
  have eq := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nat
  subst v
  obtain_dep ⟨f,fn,new⟩ := fresh h.zfc ez wn pos j h.injective h.full sub g
  refine ⟨f,fn,?_⟩
  intro y eq
  subst f
  obtain_dep ⟨o,_,ho⟩ := nat.1.1
  obtain_dep ⟨i,_,_,x,z,ix,iz,ne⟩ := new y
    (reflect_graph h.zfc ez j h.injective h.full fn) o ho
  exact ne (fn.1.2 i z x iz ix)

/-- The floor for the continuum comes from a new branch over every
prefix. The ceiling uses CH and prefix density. Pointwise preservation
then gives the three small invariants independently of that floor. -/
theoremₛ exact_values (top : TreeFactor.Full.{u} L) (spec : Presents.{u} L)
    (keep : Derives ZFC (Bounding.forced (TreeFactor.formula L)))
    {κ P} (ground : GroundCH_d pairs ω κ γ P) (it : iter)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      ∃ Q, Values.BaseValues_d (pairing ez) (e ω) (e κ) (e γ) Q ∧
        LeastSize (pairing ez) (e κ) (UnboundedFamily (pairing ez) (e ω)) ∧
        LeastSize (pairing ez) (e κ) (DominatingFamily (pairing ez) (e ω)) ∧
        LeastSize (pairing ez) (e κ) (SplittingFamily (later) (e ω)) := by
  obtain ⟨hw,one,two,power,ch⟩ := ground
  obtain ⟨wk,kg,_,_,gr⟩ := successor_facts Z hw one two
  have pr := (presentation L top spec).projections
  obtain ⟨rule,proper⟩ := rules Z hw (Definable.factor Z _ pr (Definable.nilEnv ω))
  obtain_dep ⟨_,seq⟩ := gr.hasCofinalSequence
  obtain_dep ⟨ez,e,chk,all,inj,nat,missing⟩ := missing_of_fresh Z hw it.1 it.2.1
    (row_iteration_proper_l Z hw rule proper it γ D V hd hv) gr (two.1.transitive κ kg ω wk)
    hd hv gen (fun {_ _ _} ha hb hr ez {_} h {_} nat =>
      fresh_at Z L top spec hw it seq.isLimitOrdinal ha hb hr hd hv gen ez h nat)
  have density := prefix_density Z hw one two power ch pr (realSized L spec) (sepFactor L spec) it
  obtain_dep ⟨o,t,reg,Q,py,cap⟩ := two_model Z hw one two power ch rule proper it density hd hv gen
    ez e chk all inj nat
  have c := continuum_of_missing ez nat py reg.1 (fun μ X => missing _ μ X reg) cap
  obtain_dep ⟨W,space⟩ := ZF.exists_functionSpace zf pairs ω ω
  obtain_dep ⟨f,hf⟩ := function_space_bound Z hw power space
  obtain_dep ⟨g,hg⟩ := ch.2.symm zf pairs
  obtain_dep ⟨j,hj⟩ := ZF.exists_compositionInjection zf pairs hf hg.1
  have checked := Bounding.preserves Z _ keep hw (Bounding.full Z hw space) it hd hv gen
  have cof := (Bounding.checked_iff Z (it.1.stages γ D V hd hv).base ez e chk).mp checked
  exact ⟨ez,e,chk,all,inj,Q,⟨nat,o,t,py,c⟩,
    bds_of_cofinal ez nat o ⟨e j,image_injection_l e inj all hj⟩ cof⟩

end BinaryTree

end InfinitaryCombinatorics.CountableSupport
