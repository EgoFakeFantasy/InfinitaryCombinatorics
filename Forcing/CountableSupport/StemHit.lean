import StemHigh

/-! Given two infinite sets X and Y and a function g in the factor
model, hit Y above g at arbitrarily late arguments in X. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Stem
open Localization
variable {ω A T b i s F H n p q t m : M.Domain} {U : M.Domain → Prop} {C R : BinarySchema 1}

variable (M : Structure.{u}) (R : BinarySchema 1) in
set_predicate KeepOrPick_d / keepOrPick_m (ω s F n Y g i a) in M using R :=
  ⟪entry_sat_l(i,a,s) ∨ (i ∉ n ∧ newDigit_sat_l(ω,F,Y,g,i,a))⟫

theoremₛ target_extension (hw : M.IsOmega ω) (pos : Order_d C R pairs ω A T b)
    (side : HighSide pairs C R ω) {X g} (target : M.Domain → M.Domain → Prop) (xinf : InfiniteReal_d M ω X)
    (hits : ∀ i, M.mem i ω → ∃ Y, InfiniteReal_d M ω Y ∧ ∀ a, M.mem a Y → target i a)
    (fg : M.IsSetFunctionFromTo pairs g ω ω)
    (hm : M.mem m ω) (hp : M.mem p A) :
    ∃ q, M.mem q A ∧ Entry_d M q p T ∧
      ∃ t F i a x, KPair_d M q t F ∧ M.mem i X ∧ M.mem m i ∧
        Entry_d M i a t ∧ target i a ∧ Entry_d M i x g ∧ M.mem x a := by
  have order := pos
  obtain_dep ⟨_,_,mem,_,edge,_⟩ := order
  obtain_dep ⟨_,s,F,ps,ok⟩ := (mem p).mp hp
  obtain_dep ⟨⟨n,hn,fn⟩,tail,_⟩ := side s F ok
  obtain_dep ⟨l,hl,nl,ml⟩ := common_length Z hw hn hm
  obtain_dep ⟨i,ix,li⟩ := xinf.2 l hl
  have hi := xinf.1 i ix
  obtain_dep ⟨Y,yinf,chosen⟩ := hits i hi
  have ord := hw.isOrdinal kp
  have ni : M.MemberSubset n i := fun k hk => (ord.mem hi).transitive l li k (nl k hk)
  obtain_dep ⟨r,sr,hr⟩ := hw.1.2 i hi
  let ρ := ((((((Definable.nilEnv ω).push ω).push s).push F).push n).push Y).push g
  let φ : BinarySchema 6 := {
    code := closedₛ keepOrPick_m R (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel k a : φ.denote ρ k a ↔ KeepOrPick_d M R ω s F n Y g k a :=
    readₛ keepOrPick_sat_l M R Z.1 ((ρ.push k).push a) (.bound 7) (.bound 6)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨t,ft,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := r) (Y := ω) (by
    intro j hj
    by_cases old : M.mem j n
    · obtain_dep ⟨a,ha,ja⟩ := fn.2.2 j old
      exact ⟨a,ha,(rel j a).mpr (.inl ja)⟩
    obtain_dep ⟨a,ha,h⟩ := new_digit Z hw tail yinf fg (ord.transitive r hr j hj)
    exact ⟨a,ha,(rel j a).mpr (.inr ⟨old,h⟩)⟩)
  obtain_dep ⟨q,qt⟩ := (pairs).total t F
  have hq := replace_stem Z hw pos side hp ps ⟨r,hr,ft⟩ qt
  obtain_dep ⟨a,ia⟩ := (ft.2.1 i).mp sr.predecessor_mem
  have fresh : ¬ Entry_d M i a s :=
    fun h => KP.mem_irrefl_d kp i (ni i (fn.input_mem_of_pairMember h))
  obtain_dep ⟨_,ay,⟨x,gx,xa⟩,_⟩ := ((rel i a).mp (law i a ia)).resolve_left fresh
  refine ⟨q,hq,(edge q p).mpr ⟨hq,hp,t,F,s,F,qt,ps,?_,fun _ h => h,?_⟩,
    t,F,i,a,x,qt,ix,(ord.mem hi).transitive l li m ml,ia,chosen a ay,gx,xa⟩
  · intro v hv
    obtain_dep ⟨k,u,vu⟩ := fn.1.1 v hv
    have ku : Entry_d M k u s := ⟨v,vu,hv⟩
    have kn := fn.input_mem_of_pairMember ku
    obtain_dep ⟨d,kd⟩ := (ft.2.1 k).mp ((sr k).mpr (.inl (ni k kn)))
    have kd' := ((rel k d).mp (law k d kd)).resolve_right (fun bad => bad.1 kn)
    have eq := fn.1.2 k u d ku kd'
    subst d
    obtain_dep ⟨z,zu,zt⟩ := kd
    exact kpair_unique_l M Z.1 zu vu ▸ zt
  intro v hv
  obtain_dep ⟨k,u,vu⟩ := ft.1.1 v hv
  have ku : Entry_d M k u t := ⟨v,vu,hv⟩
  rcases (rel k u).mp (law k u ku) with ⟨z,zu,zs⟩ | ⟨_,_,_,legal⟩
  · exact .inl (kpair_unique_l M Z.1 zu vu ▸ zs)
  exact .inr (legal v vu)

theoremₛ hit_extension (hw : M.IsOmega ω) (pos : Order_d C R pairs ω A T b)
    (side : HighSide pairs C R ω) {X Y g} (xinf : InfiniteReal_d M ω X)
    (yinf : InfiniteReal_d M ω Y) (fg : M.IsSetFunctionFromTo pairs g ω ω)
    (hm : M.mem m ω) (hp : M.mem p A) :
    ∃ q, M.mem q A ∧ Entry_d M q p T ∧
      ∃ t F i a x, KPair_d M q t F ∧ M.mem i X ∧ M.mem m i ∧
        Entry_d M i a t ∧ M.mem a Y ∧ Entry_d M i x g ∧ M.mem x a := by
  exact target_extension Z hw pos side (fun _ a => M.mem a Y) xinf
    (fun _ _ => ⟨Y,yinf,fun _ h => h⟩) fg hm hp

variable (M : Structure.{u}) in
set_predicate Hit_d / hit_m (X Y g m q) in M :=
  ⟪∃ t F i a x, kpair_sat_l(q,t,F) ∧ i ∈ X ∧ m ∈ i ∧
    entry_sat_l(i,a,t) ∧ a ∈ Y ∧ entry_sat_l(i,x,g) ∧ x ∈ a⟫

theoremₛ hit (hw : M.IsOmega ω) (pos : Order_d C R pairs ω A T b)
    (side : HighSide pairs C R ω) (gen : Generic_d M A T A U)
    {X Y g} (xinf : InfiniteReal_d M ω X) (yinf : InfiniteReal_d M ω Y)
    (fg : M.IsSetFunctionFromTo pairs g ω ω) (hm : M.mem m ω) :
    ∃ i a x, M.mem i X ∧ M.mem m i ∧ Cell M U i a ∧ M.mem a Y ∧ Entry_d M i x g ∧ M.mem x a := by
  let ρ := ((((Definable.nilEnv X).push X).push Y).push g).push m
  let φ : UnarySchema 4 := { code := closedₛ hit_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel q : φ.denote ρ q ↔ Hit_d M X Y g m q :=
    readₛ hit_sat_l M Z.1 (ρ.push q) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨q,hq,h⟩ := Mathias.meet Z gen φ ρ (by
    intro p hp
    obtain_dep ⟨q,hq,qp,demand⟩ := hit_extension Z hw pos side xinf yinf fg hm hp
    exact ⟨q,hq,qp,(rel q).mpr demand⟩)
  obtain_dep ⟨t,F,i,a,x,qt,ix,mi,ia,ay,gx,xa⟩ := (rel q).mp h
  exact ⟨i,a,x,ix,mi,⟨q,t,F,hq,qt,ia⟩,ay,gx,xa⟩

end Stem

end InfinitaryCombinatorics.CountableSupport
