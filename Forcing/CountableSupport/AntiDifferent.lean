import AntiPromise
import StemPair

/-! Each anti-localization factor eventually avoids all functions of
its own prefix, including functions added at earlier stages. -/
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

open Stem Localization

/-- The entire original slalom is a promise. Every subsequent digit
past the stem is outside the corresponding slot. -/
theoremₛ AntiLocalization.old_slalom {A T f}
    (hw : M.IsOmega ω) (pos : Order_d antiStemTest avoidTest pairs ω A T b)
    (gen : Generic_d M A T A U) (sl : Slalom_d pairs ω f ω) :
    ∃ n, M.mem n ω ∧ ∀ i, M.mem i ω → M.mem n i →
      ∀ a x, Cell M U i a → Entry_d M i x f → ¬ M.mem a x := by
  obtain_dep ⟨p,hp,s,F,ps,hf⟩ := insert_slalom Z hw pos gen sl
  obtain_dep ⟨n,hn,fn⟩ := sequence_in Z pos (anti_side Z hw) gen hp ps
  refine ⟨n,hn,fun i hi ni a x ia ix => ?_⟩
  obtain_dep ⟨v,va,ok⟩ := promised Z hw pos gen hp ps hf fn hi ni ia
  exact (avoid_read Z ω v f).mp ok i hi a x va ix

theoremₛ AntiLocalization.avoids_prefix (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs false ω b (successor (Definable.nameSchema AntiLocalization.formula))
      (Definable.nilEnv ω) δ F K)
    (lim : M.IsLimitOrdinal γ) (ha : M.mem α γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) {j} (h : PrefixMap Z B R D V U j)
    {v : (later).Domain} (nat : (later).IsOmega v) :
    let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    ∃ d, (later).IsSetFunctionFromTo I d v v ∧ ∀ f,
      (later).IsSetFunctionFromTo I (j f) v v →
      ∃ n, n ∈ v ∧ ∀ k, k ∈ v → n ∈ k →
        ∀ x y, Entry_d (later) k x (j f) → Entry_d (later) k y d → x ≠ y := by
  intro I
  obtain_dep ⟨η,sat,H,sub,g⟩ := factor_after_for Z hw AntiLocalization.ordered it
    lim ha hb hr hd hv gen h
  obtain_dep ⟨w,wn,pos⟩ := (Stem.formula_iff h.zfc antiStemTest avoidTest η).mp sat
  have eq := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nat
  subst v
  have side := anti_side h.zfc wn
  obtain_dep ⟨d,fn,read⟩ := slot_graph h.zfc ez pos j h.injective h.full sub g
    (fun _ _ _ hp ps => sequence_in h.zfc pos side g hp ps)
    (fun _ => high_total h.zfc wn pos side g)
  refine ⟨d,fn,fun f ff => ?_⟩
  have fg := reflect_graph h.zfc ez j h.injective h.full ff
  obtain_dep ⟨s,sl,single⟩ := thin h.zfc fg
  obtain_dep ⟨n,hn,avoid⟩ := old_slalom h.zfc wn pos g sl
  refine ⟨j n,(image_member_l j h.injective h.full).mpr hn,?_⟩
  intro k hk nk x y fx dy same
  obtain ⟨i,hi,rfl⟩ := (h.full w k).mp hk
  obtain_dep ⟨l,u,fu,eq,rfl⟩ :=
    image_entry_pull_l (ZF.modelsKP (ZFC.models_zf_l h.zfc)) ez.1 j h.injective h.full fx
  have e := h.injective eq
  subst l
  subst y
  obtain_dep ⟨l,a,ia,ei,ea⟩ := slot_pull h.zfc ez j h.injective h.full sub ((read _ _).mp dy).2
  have e₁ := h.injective ei
  have e₂ := h.injective ea
  subst l
  subst a
  obtain_dep ⟨P,_,fs,_⟩ := sl
  obtain_dep ⟨v,iv⟩ := (fs.2.1 i).mp hi
  exact avoid i hi ((image_member_l j h.injective h.full).mp nk) u v ia iv (single i v u iv fu ⟨n,(image_member_l j h.injective h.full).mp nk⟩)

end InfinitaryCombinatorics.CountableSupport
