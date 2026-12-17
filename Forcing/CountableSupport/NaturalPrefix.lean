import NaturalGeneric
import LocalizationValues

/-! The same graph construction has two different consequences.
For Hechler, first put the pointwise successor of each old function
among the promises. For ED use the original promise directly. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

open Stem

variable {ω A T b : M.Domain} {N : Structure.{u}}

theoremₛ Hechler.dominates (nz : N.Models ZFC) (hw : M.IsOmega ω)
    (pos : Order_d natStemTest domTest pairs ω A T b)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ c, M.mem c a ∧ j c = y)
    {H} (sub : N.MemberSubset H (j A))
    (gen : Generic_d M A T A (fun p => N.mem (j p) H)) :
    let I := kpair_interpretation_l N nz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l nz)))
    ∃ g, N.IsSetFunctionFromTo I g (j ω) (j ω) ∧
      ∀ f, M.IsSetFunctionFromTo pairs f ω ω → Strict_d N (j ω) (j f) g := by
  intro I
  obtain_dep ⟨g,fn,tail⟩ := natural_real Z nz hw pos (dom_high Z hw) j inj full sub gen
  refine ⟨g,fn,?_⟩
  intro f ff
  obtainₛ d,fd,read := ⟪i ∈ ω ↦ a ∈ ω |
    ∃ x, entry_sat_l(i,x,f) ∧ Formula.satisfies_isSuccessor_iff(a,x)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨x,fx⟩ := (ff.2.1 i).mp hi
    obtainₛ a,sa := ⟪succₛ(x)⟫
    exact ⟨a,x,fx,sa⟩
  case unique =>
    rintro i _ a c ⟨x,fx,sx⟩ ⟨y,fy,sy⟩
    have e := ff.1.2 i x y fx fy
    subst y
    exact Structure.SuccessorOf.eq Z.1 sx sy
  case bound =>
    rintro i a _ ⟨x,fx,sx⟩
    obtain_dep ⟨y,sy,hy⟩ := hw.1.2 x (ff.output_mem_of_pairMember fx)
    exact Structure.SuccessorOf.eq Z.1 sy sx ▸ hy
  obtain_dep ⟨n,hn,after⟩ := tail d fd
  have mem {x y} : N.mem (j x) (j y) ↔ M.mem x y := image_member_l j inj full
  refine ⟨j n,mem.mpr hn,?_⟩
  intro k hk nk x y fx gy
  obtain ⟨i,hi,rfl⟩ := (full ω k).mp hk
  obtain_dep ⟨a,v,_,ga,va,ok⟩ := after i hi (mem.mp nk)
  obtain_dep ⟨l,u,fu,e,rfl⟩ := image_entry_pull_l kp nz.1 j inj full fx
  have eq := inj e
  subst l
  obtain_dep ⟨t,st,_⟩ := hw.1.2 u (ff.output_mem_of_pairMember fu)
  have dt := (read i t).mpr ⟨hi,u,fu,st⟩
  have le := (dom_read Z ω v d).mp ok i hi a t va dt
  exact fn.1.2 (j i) (j a) y ga gy ▸ mem.mpr (le u st.predecessor_mem)

variable {δ F K γ D V α B R : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

theoremₛ Hechler.dominate_prefix (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs false ω b (successor (Definable.nameSchema Hechler.formula))
      (Definable.nilEnv ω) δ F K)
    (lim : M.IsLimitOrdinal γ) (ha : M.mem α γ)
    (hb : Entry_d M α B F) (hr : Entry_d M α R K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) {j} (h : PrefixMap Z B R D V U j)
    {v : (later).Domain} (nat : (later).IsOmega v) :
    let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
    ∃ g, (later).IsSetFunctionFromTo I g v v ∧ ∀ y,
      (later).IsSetFunctionFromTo I (j y) v v → Strict_d (later) v (j y) g := by
  intro I
  obtain_dep ⟨η,sat,H,sub,g⟩ := factor_after_for Z hw Hechler.ordered it lim ha hb hr hd hv gen h
  obtain_dep ⟨w,wn,pos⟩ := (Stem.formula_iff h.zfc natStemTest domTest η).mp sat
  have eq := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nat
  subst v
  obtain_dep ⟨d,fn,tail⟩ := Hechler.dominates h.zfc ez wn pos j h.injective h.full sub g
  exact ⟨d,fn,fun y hy => tail y (reflect_graph h.zfc ez j h.injective h.full hy)⟩

/-- The new function differs eventually from every function
in the given prefix, including functions away from the ground. -/
theoremₛ EventuallyDifferent.avoids_prefix (hw : M.IsOmega ω)
    (it : Row_iteration_d pairs false ω b (successor (Definable.nameSchema EventuallyDifferent.formula))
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
  obtain_dep ⟨η,sat,H,sub,g⟩ := factor_after_for Z hw EventuallyDifferent.ordered it
    lim ha hb hr hd hv gen h
  obtain_dep ⟨w,wn,pos⟩ := (Stem.formula_iff h.zfc natStemTest diffTest η).mp sat
  have eq := PrefixMap.same_omega Z h (it.1.stages γ D V hd hv).order gen wn nat
  subst v
  obtain_dep ⟨d,fn,tail⟩ := natural_real h.zfc ez wn pos (diff_high h.zfc w) j h.injective h.full sub g
  refine ⟨d,fn,?_⟩
  intro f ff
  obtain_dep ⟨n,hn,after⟩ := tail f (reflect_graph h.zfc ez j h.injective h.full ff)
  refine ⟨j n,(image_member_l j h.injective h.full).mpr hn,?_⟩
  intro k hk nk x y fx dy
  obtain ⟨i,hi,rfl⟩ := (h.full w k).mp hk
  obtain_dep ⟨a,t,_,da,ta,ok⟩ := after i hi ((image_member_l j h.injective h.full).mp nk)
  obtain_dep ⟨l,u,fu,eq,rfl⟩ :=
    image_entry_pull_l (ZF.modelsKP (ZFC.models_zf_l h.zfc)) ez.1 j h.injective h.full fx
  have e := h.injective eq
  subst l
  intro same
  have ua := h.injective (same.trans (fn.1.2 (j i) y (j a) dy da))
  subst u
  exact (diff_read h.zfc w t f).mp ok i hi a a ta fu (fun _ => Iff.rfl)

namespace Hechler
local_alias "iter" => Row_iteration_d pairs false ω b (successor (Definable.nameSchema formula))
  (Definable.nilEnv ω) δ F K

theoremₛ exact_values {cf} (hw : M.IsOmega ω) (it : iter)
    (hc : M.IsCofinality pairs cf γ) (large : M.mem ω cf)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    ∃ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) ∧
      (∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) ∧ Function.Injective e ∧
      (later).IsOmega (e ω) ∧
      let I := kpair_interpretation_l (later) ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
      ∀ ν, (later).IsCofinality I ν (e γ) →
        LeastSize I ν (UnboundedFamily I (e ω)) ∧ LeastSize I ν (DominatingFamily I (e ω)) := by
  obtain_dep ⟨_,seq⟩ := hc.hasCofinalSequence
  refine exact_finite Z chain hw it hc large hd hv gen ?_
  intro α B R ha hb hr ez j h v nat
  exact dominate_prefix Z hw it seq.isLimitOrdinal ha hb hr hd hv gen ez h nat

end Hechler

end InfinitaryCombinatorics.CountableSupport
