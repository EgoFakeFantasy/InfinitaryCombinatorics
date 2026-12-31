import SilverSplitter
import FiniteReading
import SplitTransport
import BinaryProper

/-! A single later Silver coordinate splits even a new small family at the limit. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Silver
open BinaryTree YesMetaZFC.SetTheory.Descriptive
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}
local_alias "poset" => BinaryTree.Order pairs w B S A T true

variable {ω K V R cf : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U
local_alias "iter" => Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula))
  (Definable.nilEnv ω) δ F K

theoremₛ split_at (hw : M.IsOmega ω) (it : iter)
    (lim : M.IsLimitOrdinal γ) (ha : M.mem α γ) (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) {j} (h : PrefixMap Z B R D V U j)
    {v : (later).Domain} (nat : (later).IsOmega v) :
    ∃ Y, (later).MemberSubset Y v ∧
      ∀ X, InfiniteReal_d (later) v (j X) → Split_d (later) v (j X) Y := by
  obtain_dep ⟨η,sat,H,sub,g⟩ := factor_after Z hw ordered it lim ha hb hr hd hv gen h
  obtain_dep ⟨w,wn,pos⟩ := (TreeFactor.formula_iff h.zfc test η).mp sat
  obtain_dep ⟨C,tree⟩ := silver_order h.zfc pos
  have eq := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nat
  subst v
  obtain_dep ⟨Y,sw,cut⟩ := splitter h.zfc ez wn tree j h.injective h.full sub g
  exact ⟨Y,sw,fun X hx => cut X ((infinite_iff j h.injective h.full).mp hx)⟩

/-- The length has uncountable cofinality in the ground. The
bound on reaping uses its cofinality computed at the final row. -/
theoremₛ lower (hw : M.IsOmega ω) (it : iter)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (nat : (later).IsOmega (e ω)) {ν} (cof : (later).IsCofinality (pairing ez) ν (e γ)) :
    ∀ μ X, μ ∈ ν → (later).CardinalLessOrEqual (pairing ez) X μ →
      ¬ ReapingFamily (later) (e ω) X := by
  obtain_dep ⟨_,seq⟩ := hc.hasCofinalSequence
  obtain ⟨rule,pr⟩ := rules Z hw (Definable.factor Z _ Silver.presentation.projections
    (Definable.nilEnv ω))
  have proper := row_iteration_proper_l Z hw rule pr it γ D V hd hv
  intro μ X lt size reap
  have refl : M.CardinalLessOrEqual pairs ω ω := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨α,B,R,ha,hb,hr,j,h,old⟩ := Definable.supported_prefix Z hw it.1 it.2.1 proper
    hc large hd hv gen ez e chk full inj cof lt size refl (fun x hx => (reap.1 x hx).1)
  obtain_dep ⟨Y,sw,cut⟩ := split_at Z hw it seq.isLimitOrdinal ha hb hr hd hv gen ez h nat
  obtain_dep ⟨x,hx,no⟩ := reap.2 Y sw
  obtain ⟨y,rfl⟩ := old x hx
  exact no (cut y (reap.1 _ hx))

end Silver
end InfinitaryCombinatorics.CountableSupport
