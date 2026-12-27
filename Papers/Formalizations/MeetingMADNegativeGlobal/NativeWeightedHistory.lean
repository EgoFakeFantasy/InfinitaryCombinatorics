import Formalizations.MeetingMADNegativeGlobal.NativeChosenRichStage
import Formalizations.MeetingMADNegativeGlobal.ReflectedRichFactorReduction

/-! A single actual countable-support iteration handles every final MAD
using the same fixed dyadic summable source, without a restriction on the
external well-foundedness of its countable ground model. -/
namespace Formalizations.MeetingMADNegativeGlobal.StageFactor
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.Jensen
open Formalizations.MeetingMADNegativeInner
open YesMetaZFC.SetTheory.Descriptive
universe u
set_option maxHeartbeats 0
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf

theorem restriction_eq {F i B C : M.Domain}
    (hB : M.IsRestrictionOf pairs B F i)
    (hC : M.IsRestrictionOf pairs C F i) : B = C := by
  apply Z.1.eq_of_same_members
  intro t
  constructor
  · intro ht
    obtain ⟨a,b,hp⟩ := hB.1 t ht
    obtain ⟨z,hz,hm⟩ := (hC.2 a b).mpr ((hB.2 a b).mp ⟨t,hp,ht⟩)
    have eq := kpair_unique_l M Z.1 hp hz
    subst z
    exact hm
  · intro ht
    obtain ⟨a,b,hp⟩ := hC.1 t ht
    obtain ⟨z,hz,hm⟩ := (hB.2 a b).mpr ((hC.2 a b).mp ⟨t,hp,ht⟩)
    have eq := kpair_unique_l M Z.1 hp hz
    subst z
    exact hm

/-- The fixed weighted indexed iteration has a genuine generic extension
where the fixed dyadic ideal Katětov-bounds the ideal of every infinite
MAD family. This uses the actual diamond name decoder, properness,
Laver-preservation, reflection, and permanent local packet receipts. -/
theorem weighted_history_final
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (vl : M.SatisfiesSentence Axioms.vl_axiom)
    {w κ γ P S : M.Domain} (hw : M.IsOmega w)
    (one : M.IsHartogsNumber pairs κ w)
    (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P w) (ch : M.IsCardinalOf pairs κ P)
    (cofs : ∀ a, M.mem a S → M.IsCofinality pairs κ a)
    (diamond : Diamond.Exists_d γ S) :
    ∃ D V U, Cond_order_d M D V D ∧ Generic_d M D V D U ∧
      (extension_l M zf D V D U).SatisfiesSentence fixedDyadicAllMadSentence := by
  obtain_dep ⟨h,bh,dh,_⟩ := summable_laver_width_exists Z hw
  obtain_dep ⟨K,W,grid,_⟩ := dyadic_grid_exists Z hw
  obtain_dep ⟨Pbook,book,_,seq,_⟩ := diamondBook_exact γ S diamond
  obtain_dep ⟨wk,kg,inf,regκ,regγ⟩ := successor_facts Z hw one two
  have wg := two.1.transitive κ kg w wk
  have infγ : M.IsInfiniteCardinal pairs w γ :=
    ⟨regγ.1, ZF.exists_inclusionInjection zf pairs (regγ.1.1.transitive.memberSubset wg)⟩
  obtain_dep ⟨Ppair,pairprod⟩ := ZF.exists_cartesianProduct zf pairs γ γ
  have id : M.CardinalLessOrEqual pairs γ γ :=
    ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨g,pairfn⟩ := ZF.infinite_product_l pairs zf hw infγ id id pairprod
  let θ := preferred weightedRich
  let ψ := selector θ
  let ρ := globalEnv g κ w γ S book K W h
  let spec := actual_weighted_selector_valid.{u}
  have factor : IndexedFactor.Proper Z ψ ρ := indexed_proper Z θ vl seq enum onto spec
  have laver : IndexedFactor.LocallyLaver Z ψ ρ := indexed_laver Z θ spec
  obtain_dep ⟨δ,b,F,L,D,V,sδ,it,hd,hv,proper,reads⟩ :=
    IndexedFactor.iterate Z hw regγ wg factor
  let last := it.1.stages γ D V hd hv
  obtain_dep ⟨U,gen,gb⟩ := internal_generic_l last.order enum onto last.base
    (fun eq => KP.mem_irrefl_d kp D (eq ▸ last.base))
  let N := extension_l M zf D V D U
  let ZN := preserves_zfc_l last.order Z gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l last.order zf gen gb
  have nat := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ZN)) hw
  have gridN := image_dyadic_grid Z ZN e inj full hw nat grid
  obtain_dep ⟨X,family⟩ := Narrow.tests Z w
  have captured := (Narrow.checked_iff Z last.base ZN e chk).mp
    (IndexedFactor.iteration_capture Z enum onto hw factor laver family it hd hv gen)
  refine ⟨D,V,U,last.order,gen,(fixed_dyadic_sentence_iff ZN).mpr
    ⟨e w,e K,e W,nat,gridN,?_⟩⟩
  intro A mad
  have allmad : ∀ (ez : N.Models ZFC) (e' : M.Domain → N.Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e' a)) →
      MadFamily_d (pairing ez) (e' w) A := by
    intro ez e' chk'
    have same : e' = e := funext (fun a => by
      obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf last.base a
      exact qval_unique_l (chk' a s cs) (chk a s cs))
    subst e'
    exact mad
  obtain_dep ⟨α,β,B,R,D',V',F',L',rA,an,tn,un,ha,hβ,succ,hB,hR,hd',hv',rf,rl,
    input,raw,step,j,pref,f₀,chk₀,full₀,inj₀,nat₀,X',A',Q,J,top,Usel,Dspace,Sspace,
    valA,range,madA,subA,va,vt,vu,sel,alphabet,space,pos⟩ :=
    chosen_rich_stage Z enum onto vl hw one two power ch seq cofs pairprod pairfn grid bh dh it hd hv gen allmad
  obtain ⟨rule,pr⟩ := IndexedFactor.rules Z hw factor
  obtain_dep ⟨F'',L'',rf',rl',part,action⟩ := row_iteration_step_l zf hw rule it hd' hv'
  have sameF := restriction_eq Z rf' rf
  have sameL := restriction_eq Z rl' rl
  subst F''
  subst L''
  have ib : Entry_d M α B F' := (rf.2 α B).mpr ⟨succ.predecessor_mem,hB⟩
  have ir : Entry_d M α R L' := (rl.2 α R).mpr ⟨succ.predecessor_mem,hR⟩
  obtain_dep ⟨an',tn',un',raw',na,nt,nu,pre,greatest,proper',unique⟩ :=
    factor β F' L' b part.1 α B R succ ib ir
  obtain ⟨rfl,rfl,rfl⟩ := unique an tn un raw
  let first := it.1.stages α B R hB hR
  let second := it.1.stages β D' V' hd' hv'
  have cross := it.1.links α β B R D' V' hB hR hd' hv'
    (fun x hx => (succ x).mpr (.inl hx))
  have link := it.1.links β γ D' V' D V hd' hv' hd hv
    (regγ.1.1.transitive.memberSubset hβ)
  obtain_dep ⟨k,pref₂⟩ := prefix_model Z second.order last.order link gen
  obtain_dep ⟨p,gp⟩ := pref.generic.inhabited
  have gb₀ := pref.generic.upward p b gp first.base (first.top p (pref.generic.proper p gp).1)
  exact reflected_rich_factor_reduction Z first.order second.order last.order gen cross step pre
    pref pref₂ gb₀ va vt (packet_order_top pref.zfc pos).1 hw grid bh dh family
    f₀ chk₀ full₀ inj₀ nat₀ ZN e chk nat captured mad subA madA sel alphabet space pos

#print axioms restriction_eq
#print axioms weighted_history_final

end Formalizations.MeetingMADNegativeGlobal.StageFactor
