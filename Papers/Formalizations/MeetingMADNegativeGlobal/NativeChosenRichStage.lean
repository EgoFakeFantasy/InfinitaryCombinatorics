import Formalizations.MeetingMADNegativeGlobal.NativeWeightedChoice
import Formalizations.MeetingMADNegativeInner.NativeCHCardinal

namespace Formalizations.MeetingMADNegativeGlobal.StageFactor
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Jensen
open Formalizations.MeetingMADNegativeInner
open YesMetaZFC.SetTheory.Descriptive
universe u
set_option maxHeartbeats 0
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf
variable {w κ γ P δ F L b D V : M.Domain} {U : M.Domain → Prop}
variable {g S Pbook book Ppair K W h : M.Domain}
local_alias "θ" => preferred weightedRich
local_alias "ψ" => selector θ
local_alias "ρ" => globalEnv g κ w γ S book K W h
local_alias "later" => extension_l M zf D V D U

/-- At the actual diamond reflection stage, its true proper prefix
satisfies CH. Therefore the actual preferred factor names evaluate
to the genuine rich-packet order with exactly the reflected MAD,
not to the standard Laver fallback. -/
theorem chosen_rich_stage
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (vl : M.SatisfiesSentence Axioms.vl_axiom)
    (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs κ w)
    (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P w) (ch : M.IsCardinalOf pairs κ P)
    (seq : Diamond.Sequence_d γ S Pbook book)
    (cofs : ∀ a, M.mem a S → M.IsCofinality pairs κ a)
    (pairprod : M.IsCartesianProduct pairs Ppair γ γ)
    (pairfn : M.IsSetInjectionFromTo pairs g Ppair γ)
    (grid : DyadicGrid_d pairs w K W) (bh : Narrow.Budget_d pairs w h)
    (dh : DyadicBudget_d pairs w h)
    (it : Row_iteration_d pairs true w b (IndexedFactor.successor ψ) ρ δ F L)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V L) (gen : Generic_d M D V D U)
    {A : (later).Domain}
    (mad : ∀ (ez : (later).Models ZFC) (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) →
      MadFamily_d (pairing ez) (e w) A) :
    ∃ α β B R D' V' F' L' rA an tn un,
      M.mem α γ ∧ M.mem β γ ∧ M.SuccessorOf β α ∧
      Entry_d M α B F ∧ Entry_d M α R L ∧ Entry_d M β D' F ∧ Entry_d M β V' L ∧
      M.IsRestrictionOf pairs F' F β ∧ M.IsRestrictionOf pairs L' L β ∧
      StageInput_d pairs g κ w γ S book α F' L' b B rA ∧
      IndexedFactor.names ψ ρ β F' L' B R b an tn un ∧
      Row_next_d M α B R b an tn un D' V' ∧
      let E := extension_l M zf B R B (fun p => M.mem p B ∧ U p)
      ∃ j, ∃ pref : PrefixMap Z B R D V U j,
        ∃ f₀ : M.Domain → E.Domain,
          (∀ a s, Check_d M b a s → Qval_d M B R B (fun p => M.mem p B ∧ U p) s (f₀ a)) ∧
          (∀ a y, E.mem y (f₀ a) ↔ ∃ x, M.mem x a ∧ f₀ x = y) ∧ Function.Injective f₀ ∧
          E.IsOmega (f₀ w) ∧
        ∃ X' A' Q J u Usel Dspace Sspace,
          Qval_d M B R B (fun p => M.mem p B ∧ U p) rA X' ∧
          MADReflection.SectionRange_d E (f₀ w) (f₀ α) X' A' ∧
          MadFamily_d (pairing pref.zfc) (f₀ w) A' ∧
          (later).MemberSubset (j A') A ∧
          Qval_d M B R B (fun p => M.mem p B ∧ U p) an Q ∧
          Qval_d M B R B (fun p => M.mem p B ∧ U p) tn J ∧
          Qval_d M B R B (fun p => M.mem p B ∧ U p) un u ∧
          NativeSelective (pairing pref.zfc) (f₀ w) A' Usel ∧
          PacketAlphabet_d (pairing pref.zfc) (f₀ w) Dspace ∧
          Fseq_space_d (pairing pref.zfc) (f₀ w) Dspace Sspace ∧
          PacketPoset_d (pairing pref.zfc) (f₀ w) A' Usel (f₀ K) Dspace Sspace Q J u := by
  let spec := actual_weighted_selector_valid.{u}
  have factor : IndexedFactor.Proper Z ψ ρ := indexed_proper Z θ vl seq enum onto spec
  have small : IndexedFactor.LocallyRealSized Z ψ ρ := indexed_realSized Z θ spec
  have sep : IndexedFactor.LocallySeparative Z ψ ρ := indexed_separative Z θ spec
  obtain_dep ⟨α,β,B,R,D',V',F',L',rA,an,tn,un,hα,hβ,succ,hb,hr,hd',hv',rf,rl,
      input,raw,step,j,pref,f₀,checks,nat,X',A',valA,range,madA,subA⟩ :=
    IndexedFactor.diamond_reflection Z enum onto vl hw one two power ch seq cofs pairprod pairfn
      factor small sep it hd hv gen mad
  let st := it.1.stages α B R hb hr
  let E := extension_l M zf B R B (fun p => M.mem p B ∧ U p)
  let CE := pref.zfc
  let ze := ZFC.models_zf_l CE
  obtain_dep ⟨p,gp⟩ := pref.generic.inhabited
  have gb := pref.generic.upward p b gp st.base (st.top p (pref.generic.proper p gp).1)
  obtain_dep ⟨f₁,checks₁,full₁,inj₁⟩ := check_map_l st.order zf pref.generic gb
  have eqf : f₁ = f₀ := funext (fun a => by
    obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf st.base a
    exact qval_unique_l (checks₁ a s cs) (checks a s cs))
  subst f₁
  obtain ⟨rule,pr⟩ := IndexedFactor.rules Z hw factor
  have properAt := row_iteration_proper_l Z hw rule pr it
  have prB := properAt α B R hb hr
  have density := IndexedFactor.countable_density Z enum onto hw one two power ch factor small sep it
  obtain_dep ⟨Db,db,dbsize,dbdense⟩ := density α B R hα hb hr
  obtain_dep ⟨wk,kg,inf,rκ,rγ⟩ := successor_facts Z hw one two
  obtain_dep ⟨Py,powY⟩ := ZF.exists_powerSet ze (f₀ w)
  have capY := proper_continuum Z hw power ch inf dbsize dbdense st.order prB pref.generic gb
    CE f₀ checks full₁ inj₁ nat powY
  have oneY := proper_omega_one_l st.order Z pref.generic hw prB gb f₀ inj₁ full₁ checks one
  have chY := CH_of_hartogs_bound CE nat oneY powY capY
  have gridY := image_dyadic_grid Z CE f₀ inj₁ full₁ hw nat grid
  have bhY := Narrow.image_budget Z CE f₀ inj₁ full₁ bh
  have dhY := image_dyadic_budget Z CE f₀ inj₁ full₁ hw nat dh
  have oa := it.1.conditions.1.mem ((it.1.conditions.2.2 α).mpr ⟨B,hb⟩)
  obtain_dep ⟨rA',cw,ck,cW,ch,ca,input',wo,ko,Wo,ho,ao,η,vals,Q,J,u,vq,vj,vu,good⟩ :=
    evaluate_stage Z θ st oa succ it.1.empty ((selector_read Z θ).mp raw) pref.generic
  obtain_dep ⟨rr,rin,rn,uniq⟩ := stageInput_exists_unique Z
    (g:=g) (w:=κ) (om:=w) (γ:=γ) (α:=α) (F:=F') (H:=L') seq st.base it.1.empty
  have same := (uniq rA' input').trans (uniq rA input).symm
  subst rA'
  have e5 := qval_unique_l (vals 5) (checks w cw wo)
  have e4 := qval_unique_l (vals 4) (checks K ck ko)
  have e3 := qval_unique_l (vals 3) (checks W cW Wo)
  have e2 := qval_unique_l (vals 2) (checks h ch ho)
  have e1 := qval_unique_l (vals 1) (checks α ca ao)
  have e0 := qval_unique_l (vals 0) valA
  have available := weighted_rich_available CE nat gridY bhY dhY range madA oneY powY chY
  have available' : ∃ T' A'' t', RichRelation_d weightedRich
      (η.bound 5) (η.bound 4) (η.bound 3) (η.bound 2) (η.bound 1) (η.bound 0) T' A'' t' := by
    rw [e5,e4,e3,e2,e1,e0]
    exact available
  have rich := weightedRich_read CE |>.mp
    (preferred_rich_of_available CE weightedRich η J Q u good available')
  rw [e5,e4,e3,e2,e1,e0] at rich
  obtain_dep ⟨_,_,_,_,A'',Usel,Dspace,Sspace,range',mad',select,alphabet,space,pos⟩ := rich
  have eqA := CE.1.eq_of_same_members A'' A' (fun a => (range' a).trans (range a).symm)
  subst A''
  exact ⟨α,β,B,R,D',V',F',L',rA,an,tn,un,hα,hβ,succ,hb,hr,hd',hv',rf,rl,input,raw,step,
    j,pref,f₀,checks,full₁,inj₁,nat,X',A',Q,J,u,Usel,Dspace,Sspace,valA,range,madA,subA,
    vq,vj,vu,(actual_selective_iff CE).mp select,alphabet,space,pos⟩

#print axioms chosen_rich_stage
end Formalizations.MeetingMADNegativeGlobal.StageFactor
