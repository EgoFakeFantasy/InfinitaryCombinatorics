import LocalizationSentence
import DensityInduction

/-! The density calculation applies to finite-support iterations with
ccc factors of size at most the continuum of the intermediate model. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

open Stem

/-- Stems fit in a countable label set. The side condition is a
finite subset of a space of size at most the continuum, with finiteness taken in the factor model. -/
theoremₛ Stem.family_bound {N : Structure.{u}} (z : N.Models ZFC) {w P k A T b S X}
    {C R : BinarySchema 1} (hw : N.IsOmega w) (pool : N.CardinalLessOrEqual (pairing z) X P)
    (inf : N.IsInfiniteCardinal (pairing z) w k) (cap : N.CardinalLessOrEqual (pairing z) P k)
    (pos : Order_d C R (pairing z) w A T b) (count : N.CardinalLessOrEqual (pairing z) S w)
    (bound : ∀ s F, Admits (M := N) C w s F → N.mem s S ∧ Finite_d (pairing z) w F ∧
      N.MemberSubset F X) :
    N.CardinalLessOrEqual (pairing z) A k := by
  let I := pairing z
  have h := ZFC.models_zf_l z
  obtain_dep ⟨i,hi⟩ := count
  obtain_dep ⟨j,hj⟩ := inf.2
  have small := ZF.exists_compositionInjection h I hi hj
  obtain_dep ⟨f,hf⟩ := pool
  obtain_dep ⟨g,hg⟩ := cap
  obtain_dep ⟨B,side,sz⟩ := ZF.finite_family_space_l I h hw inf
    (ZF.exists_compositionInjection h I hf hg)
  obtainₛ W, prod := ⟪S × B⟫ using I
  obtain_dep ⟨l,hl⟩ := ZF.infinite_product_l I h hw inf small sz prod
  obtain_dep ⟨_,_,mem,_⟩ := pos
  have sub : N.MemberSubset A W := by
    intro p hp
    obtain_dep ⟨_,s,F,ps,ok⟩ := (mem p).mp hp
    obtain_dep ⟨label,fin,inc⟩ := bound s F ok
    exact (prod p).mpr ⟨s,label,F,(side F).mpr
      ⟨inc,fin⟩,ps⟩
  obtain_dep ⟨r,hr⟩ := ZF.exists_inclusionInjection h I sub
  exact ZF.exists_compositionInjection h I hr hl

theoremₛ Stem.size_bound {N : Structure.{u}} (z : N.Models ZFC) {w P k A T b S}
    {C R : BinarySchema 1} (hw : N.IsOmega w) (power : N.IsPowerSetOf P w)
    (inf : N.IsInfiniteCardinal (pairing z) w k) (cap : N.CardinalLessOrEqual (pairing z) P k)
    (pos : Order_d C R (pairing z) w A T b) (count : N.CardinalLessOrEqual (pairing z) S w)
    (bound : ∀ s F, Admits (M := N) C w s F → N.mem s S ∧ Finite_d (pairing z) w F ∧
      ∀ f, N.mem f F → N.IsSetFunctionFromTo (pairing z) f w w) :
    N.CardinalLessOrEqual (pairing z) A k := by
  let I := pairing z
  have h := ZFC.models_zf_l z
  obtain_dep ⟨X,space⟩ := ZF.exists_functionSpace h I w w
  apply Stem.family_bound z hw (function_space_bound z hw power space) inf cap pos count
  intro s F h
  obtain ⟨label,fin,fns⟩ := bound s F h
  exact ⟨label,fin,fun f hf => (space f).mpr (fns f hf)⟩

theoremₛ Localization.realSized : RealSized.{u} Localization.formula := by
  intro N z η sat w P k hw power inf cap
  obtain_dep ⟨a,ha,pos⟩ := (Stem.formula_iff z locStemTest catchTest η).mp sat
  have eq := Structure.IsOmega.eq_l z.1 ha hw
  subst a
  obtain_dep ⟨S,count,bound⟩ := loc_stems z hw
  apply Stem.size_bound z hw power inf cap pos count
  intro s F ok
  exact ⟨bound s F ok,((loc_read z w s F).mp ok).2⟩

variable {ω κ γ P δ b F K D V : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

theoremₛ finite_upper {φ : UnarySchema 2} (spec : Definable.IsCCC.{u} φ)
    (sized : RealSized.{u} φ) (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ground : GroundCH_d pairs ω κ γ P)
    (it : Row_iteration_d pairs false ω b (successor (Definable.nameSchema φ))
      (Definable.nilEnv ω) δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (nat : (later).IsOmega (e ω)) {Q} (py : (later).IsPowerSetOf Q (e ω)) :
    (later).CardinalLessOrEqual (pairing ez) Q (e γ) := by
  obtain_dep ⟨hw,one,two,power,ch⟩ := ground
  obtain ⟨wk,kg,inf,_,reg⟩ := successor_facts Z hw one two
  have proper i B R (hb : Entry_d M i B F) (hr : Entry_d M i R K) :=
    ccc_proper_l (it.1.stages i B R hb hr).order Z hw (Definable.chain Z φ spec hw it i B R hb hr)
  have den := density_of_rows Z enum onto hw one two power ch spec.toOrdered sized
    (fun h => by contradiction) proper it
  have zn := ZFC.models_zf_l ez
  have wg := two.1.transitive κ kg ω wk
  have second := (Values.checked_successors Z spec hw one two it hd hv gen ez e chk full inj nat).2.1
  have into {a} (h : M.mem a γ) := ZF.exists_inclusionInjection zn (pairing ez)
    (second.1.transitive.memberSubset ((image_member_l e inj full).mpr h))
  have len : (later).CardinalLessOrEqual (pairing ez) (e γ) (e γ) :=
    ZF.exists_inclusionInjection zn (pairing ez) (fun _ h => h)
  have bound := prefix_bound_of_proper Z hw it.1 proper power ch inf den ez e chk (into kg)
  exact (continuum_iff_of_cover Z hw it.1 (finite_domains Z hw it.2.1)
    (proper γ D V hd hv) reg wg hd hv gen ez e chk py ⟨second.isCardinal zn (pairing ez),into wg⟩ len).mpr bound

theoremₛ finite_continuum {φ : UnarySchema 2} (spec : Definable.IsCCC.{u} φ)
    (sized : RealSized.{u} φ) (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ground : GroundCH_d pairs ω κ γ P)
    (it : Row_iteration_d pairs false ω b (successor (Definable.nameSchema φ))
      (Definable.nilEnv ω) δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (ez : (later).Models ZFC) (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a))
    (full : ∀ a y, y ∈ e a ↔ ∃ x, M.mem x a ∧ e x = y) (inj : Function.Injective e)
    (nat : (later).IsOmega (e ω)) {Q} (py : (later).IsPowerSetOf Q (e ω))
    (dom : LeastSize (pairing ez) (e γ) (DominatingFamily (pairing ez) (e ω))) :
    (later).IsCardinalOf (pairing ez) (e γ) Q := by
  have upper := finite_upper Z spec sized enum onto ground it hd hv gen ez e chk full inj nat py
  exact (exact_dc ez nat py dom.1 (fun μ X lt => dom.2.2 μ lt X) upper).2

end InfinitaryCombinatorics.CountableSupport
