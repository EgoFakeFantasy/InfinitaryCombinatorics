import InfinitaryCombinatorics.Forcing.Boolean.IterationSlots

/-! The concrete finite-support localization iteration of length ℵ₂.
Both minima use the same increasing width and the same terminal model. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

namespace Iteration
variable {M : Structure.{1}} (Z : M.Models ZFC) {w h c : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

include Z hw

/-- The full family of incidence relations has size at most continuum.
Small-family capture applied to singletons makes this family dominating. -/
theoremₛ loc_dom {P} (power : M.IsPowerSetOf P w) (size : M.IsCardinalOf pairs c P)
    (wc : M.mem w c) (dom : DomAt_d pairs w c)
    (id : ∀ i, M.mem i w → Entry_d M i i h)
    (small : Localization.CapturesSmall_d pairs w c) : LocDom_d pairs w h c := by
  obtainₛ W,prod := ⟪w × w⟫ using pairs
  obtainₛ Q,pq := ⟪𝒫(W)⟫
  obtainₛ A,read := ⟪s ∈ Q | slalom_sat_l(w,h,s)⟫ using pairs
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ e => e)
  obtain_dep ⟨f,hf⟩ := ZF.countable_product_l pairs zf hw refl refl prod
  obtain_dep ⟨g,hg⟩ := ZF.power_injection_l pairs zf pq power hf
  obtain_dep ⟨i,hi⟩ := ZF.exists_inclusionInjection zf pairs (source := A) (target := Q)
    (fun s hs => ((read s).mp hs).1)
  obtain_dep ⟨j,hj⟩ := ZF.exists_compositionInjection zf pairs hi hg
  obtain_dep ⟨l,hl⟩ := size.2.symm zf pairs
  refine ⟨dom.1,⟨A,ZF.exists_compositionInjection zf pairs hj hl.1,
    fun s hs => ((read s).mp hs).2,?_⟩,fun _ lt => loc_lower_dom Z hw dom h lt⟩
  intro x fn
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨X,unit⟩ := KP.exists_singleton kp x
  have cap : M.CardinalLessOrEqual pairs X w := ZF.countable_insert_l pairs zf hw
    (ZF.exists_inclusionInjection zf pairs ((hw.isOrdinal kp).transitive.memberSubset ho))
    (a := x) (fun y => (unit y).trans ⟨Or.inr,fun h => h.elim (fun hy => (empty y hy).elim) (fun e => e)⟩)
  obtain_dep ⟨s,sl,all⟩ := captured_small Z hw id small wc X cap
    (fun y hy => ((unit y).mp hy).symm ▸ fn)
  refine ⟨s,(read s).mpr ⟨(pq s).mpr ?_,sl⟩,Classical.byContradiction (all x ((unit x).mpr rfl))⟩
  intro p hp
  obtain_dep ⟨n,a,pa⟩ := sl.1.1 p hp
  have both := sl.1.2 n a ⟨p,pa,hp⟩
  exact (prod p).mpr ⟨n,both.1,a,both.2,pa⟩

omit Z hw in
theoremₛ localization_read (z : M.Models ZFC) (η : Env M 0)
    (sat : Formula.satisfies η Localization.terminal.formula) :
    Formula.satisfies η localizerTwo.formula ∧ Formula.satisfies η longSlalom.formula := by
  obtain_dep ⟨w,k,c,P,base,b,d,small⟩ :=
    (Localization.terminal_sat_l (pairing z) z.1 η).mp sat
  have nat := base.1
  have kp' := ZF.modelsKP (ZFC.models_zf_l z)
  obtainₛ h,fn,law := ⟪i ∈ w ↦ j ∈ w | j = i⟫ using (pairing z)
  have ident i hi : Entry_d M i i h := (law i i).mpr ⟨hi,rfl⟩
  have grow : ∀ m, M.mem m w → Growth_d (pairing z) w h m := by
    intro m hm
    obtain_dep ⟨a,sa,ha⟩ := nat.1.2 m hm
    refine ⟨a,ha,fun n hn ge => ⟨n,hn,ident n hn,?_⟩⟩
    rcases (nat.isOrdinal kp').wellOrder.linear.compare n hn m hm with eq | nm | mn
    · exact (ge ((sa n).mpr (.inr eq))).elim
    · exact (ge ((sa n).mpr (.inl nm))).elim
    exact mn
  obtain ⟨hd,next⟩ := read_base z base d
  have ub := bound_at z nat b
  have loc : LocBound_d (pairing z) w h c :=
    ⟨ub.1,loc_upper_bound z nat ub h,fun _ lt => captured_small z nat ident small lt⟩
  have wc := next.1.1.transitive k next.2.1 w (successor_facts z nat base.2.1 base.2.2.1).1
  have ld := loc_dom z nat base.2.2.2.1 base.2.2.2.2 wc hd.2.2.2.2.2 ident small
  exact ⟨(localizerTwo_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,h,hd,next,ub,fn,grow,loc,ld⟩,
    (longSlalom_sat_l (pairing z) z.1 η).mpr ⟨w,k,c,P,h,nat,hd.2.1,next.2.1,
      base.2.2.2.1,base.2.2.2.2,ub,hd.2.2.2.2.2,fn,grow,loc,ld⟩⟩

end Iteration

theoremₛ localization_model :
    ∃ M : Structure.{1}, M.Models (YesMetaZFC.SetTheory.Theory.insert localizerTwo
      (YesMetaZFC.SetTheory.Theory.insert longSlalom (withSentence Localization.terminal))) := by
  obtain_dep ⟨G,z,enum,onto,ω,κ,γ,P,_,_,_,_,D,V,U,ground,_,it,hd,hv,_,gen,ez⟩ :=
    Localization.long_extension
  let N := extension_l G (ZFC.models_zf_l z) D V D U
  refine ⟨N,Iteration.extend (old := Localization.terminal) ?_ Iteration.localization_read⟩
  refine ⟨ez.1,fun s hs => ?_⟩
  rcases hs with h | rfl
  · exact ez.2 s h
  rw [Structure.satisfiesSentence_iff]
  exact fun f => Localization.terminal_generic z enum onto ground it hd hv gen ⟨Fin.elim0,f⟩

theorem localization_concrete :
    Consistent (YesMetaZFC.SetTheory.Theory.insert localizerTwo ZFC) ∧
      Consistent (YesMetaZFC.SetTheory.Theory.insert longSlalom ZFC) := by
  obtain ⟨_,h⟩ := localization_model
  exact Iteration.both_consistent h

universe u
variable {G : Structure.{u}} (I : kpair_convention_l.Interpretation G) in
set_predicate BuildLocalization_d / buildLocalization_m () bound in G using I :=
  ⟪∀ ω κ γ P, groundCH_sat_l(ω,κ,γ,P) →
    ∃ δ b F K D V, Formula.satisfies_isSuccessor_iff(δ,γ) ∧
      binary_pred_anchor_l[Definable.history Localization.formula false] (rowₛ[δ,b,ω],F,K,ω) ∧
      entry_sat_l(γ,D,F) ∧ entry_sat_l(γ,V,K) ∧ row_stage_sat_l(γ,D,V,b) ∧
      (∀ i A T, entry_sat_l(i,A,F) → entry_sat_l(i,T,K) → ccc_sat_l(ω,A,T,A)) ∧
      force_all_anchor_sat_l[⟨localizerTwo_m,localizerTwo_m_freeClosed⟩] (rowₛ[],D,V,D)⟫

def buildLocalization : Sentence := ⟨buildLocalization_m,buildLocalization_m_freeClosed⟩

theoremₛ derives_buildLocalization : Derives ZFC buildLocalization := by
  apply derive_on_countable_grounds
  intro G z enum onto η
  apply (buildLocalization_sat_l (pairing z) z.1 η).mpr
  intro ω κ γ P ground
  obtain_dep ⟨δ,b,F,K,D,V,last,it,hd,hv,st⟩ :=
    Definable.supported z Localization.formula false Localization.ordered ground.1 ground.2.2.1.1
  refine ⟨δ,b,F,K,D,V,last,(Definable.history_iff z _ false ω δ b F K).mpr it,hd,hv,st,
    Definable.chain z _ Localization.chain ground.1 it,?_⟩
  intro p hp nz
  apply forces_countable_l st.order (ZFC.models_zf_l z) enum onto localizerTwo_m
    localizerTwo_m_freeClosed _ (fun i => Fin.elim0 i) hp nz
  intro U gen _ ξ _
  exact Iteration.read_small (a := Localization.terminal) (b := localizerTwo) (c := longSlalom)
    Iteration.localization_read (preserves_zfc_l st.order z gen) ξ
    (Localization.terminal_generic z enum onto ground it hd hv gen ξ)

end InfinitaryCombinatorics.Forcing.Boolean
