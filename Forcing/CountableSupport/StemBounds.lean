import StemPair
import AntiHigh
import FiniteReading
import Reaping

/-! Lower bounds on 𝔡 and 𝔯 for both natural-stem iterations.
Cofinality in the conclusion is measured in the extension. -/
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

def HighFactor (C R : BinarySchema 1) : Prop :=
  ∀ (N : Structure.{u}) (z : N.Models ZFC) {w}, N.IsOmega w → HighSide (pairing z) C R w

theoremₛ diff_factor : HighFactor.{u} natStemTest diffTest :=
  fun _ z {w} hw => natural_side z hw (diff_high z w)

theoremₛ anti_factor : HighFactor.{u} antiStemTest avoidTest :=
  fun _ z {_} hw => anti_side z hw

theoremₛ pair_at {T : M.Domain} (spec : Definable.Ordered.{u} (formula C R)) (high : HighFactor.{u} C R)
    (hw : M.IsOmega ω) (it : iter) (lim : M.IsLimitOrdinal γ) (ha : M.mem α γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α T K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) {j} (h : PrefixMap Z B T D V U j)
    {v : (later).Domain} (nat : (later).IsOmega v) :
    ∃ g S, (later).IsSetFunctionFromTo (pairing ez) g v v ∧ (later).MemberSubset S v ∧
      (∀ f, (later).IsSetFunctionFromTo (pairing ez) (j f) v v → ¬ LeStar (later) v g (j f)) ∧
      ∀ X, InfiniteReal_d (later) v (j X) → Split_d (later) v (j X) S := by
  obtain_dep ⟨η,sat,H,sub,gen'⟩ := factor_after_for Z hw spec it lim ha hb hr hd hv gen h
  obtain_dep ⟨w,wn,pos⟩ := (formula_iff h.zfc C R η).mp sat
  have eq := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nat
  subst v
  obtain_dep ⟨g,S,fn,sw,escape,split⟩ :=
    adds_pair h.zfc ez wn pos (high _ h.zfc wn) j h.injective h.full sub gen'
  exact ⟨g,S,fn,sw,fun f hf => escape f (reflect_graph h.zfc ez j h.injective h.full hf),
    fun X hx => split X ((infinite_iff j h.injective h.full).mp hx)⟩

/-- Read each competing family together at one prefix. The two
competitors may occur at different prefixes. -/
theoremₛ lower (spec : Definable.IsCCC.{u} (formula C R)) (high : HighFactor.{u} C R)
    (hw : M.IsOmega ω) (it : iter)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (nat : (later).IsOmega (e ω)) {ν} (cof : (later).IsCofinality (pairing ez) ν (e γ)) :
    (∀ μ X, μ ∈ ν → (later).CardinalLessOrEqual (pairing ez) X μ →
      ¬ DominatingFamily (pairing ez) (e ω) X) ∧
    (∀ μ X, μ ∈ ν → (later).CardinalLessOrEqual (pairing ez) X μ →
      ¬ ReapingFamily (later) (e ω) X) := by
  obtain_dep ⟨_,seq⟩ := hc.hasCofinalSequence
  have lim := seq.isLimitOrdinal
  constructor
  · intro μ X lt size dom
    obtain_dep ⟨α,B,T,ha,hb,hr,j,h,old⟩ := Definable.baire_prefix Z spec hw it hc large
      hd hv gen ez e chk full inj cof lt size dom.1
    obtain_dep ⟨g,_,fn,_,escape,_⟩ :=
      pair_at Z spec.toOrdered high hw it lim ha hb hr hd hv gen ez h nat
    obtain_dep ⟨x,hx,le⟩ := dom.2 g fn
    obtain ⟨y,rfl⟩ := old x hx
    exact escape y (dom.1 _ hx) le
  intro μ X lt size reap
  have refl : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨α,B,T,ha,hb,hr,j,h,old⟩ := Definable.finite_prefix Z spec hw it hc large
    hd hv gen ez e chk full inj cof lt size refl (fun x hx => (reap.1 x hx).1)
  obtain_dep ⟨_,S,_,sw,_,split⟩ :=
    pair_at Z spec.toOrdered high hw it lim ha hb hr hd hv gen ez h nat
  obtain_dep ⟨x,hx,no⟩ := reap.2 S sw
  obtain ⟨y,rfl⟩ := old x hx
  exact no (split y (reap.1 _ hx))

end Stem

end InfinitaryCombinatorics.CountableSupport
