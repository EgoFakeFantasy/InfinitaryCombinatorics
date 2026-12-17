import InfinitaryCombinatorics.Forcing.Boolean.IterationForcing
import LocalizationContinuum

/-! Read the union of the internal generic stems as an incidence
relation. Width is the internal identity function, including slot zero. -/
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SlotBound_d / slotBound_m (w s g) in M using I :=
  ⟪∀ f, Formula.satisfies_isFunctionFromTo_iff(f,w,w) → caught_sat_l(w,f,s) →
      leStar_sat_l(w,f,g)⟫

variable (M : Structure.{1}) in
set_predicate Ceiling_d / ceiling_m (s i t) in M :=
  ⟪∀ x, entry_sat_l(i,x,s) → x ∈ t⟫

include Z hw

theoremₛ slot_bound {s} (sl : Slalom_d pairs w h s) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ SlotBound_d pairs w s g := by
  let ρ := (Definable.nilEnv w).push s
  let φ : BinarySchema 1 := { code := closedₛ ceiling_m (.bound 2) (.bound 1) .newest }
  have readC i t : φ.denote ρ i t ↔ Ceiling_d M s i t :=
    readₛ ceiling_sat_l M Z.1 ((ρ.push i).push t) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨k,hk,_,a,sub,cap,read⟩ := sl.2 i hi
    obtain_dep ⟨t,ht,below⟩ := ZF.finite_nat_bound_l pairs zf hw ⟨k,hk,cap⟩ sub
    exact ⟨t,ht,(readC i t).mpr fun x e => below x ((read x (sl.1.2 i x e).2).mpr e)⟩)
  refine ⟨g,fn,?_⟩
  intro f hf caught
  by_contra bad
  apply caught
  intro k hk
  by_contra no
  apply bad
  refine ⟨k,hk,?_⟩
  rintro i hi ge a ha b hb ba ⟨ia,ib⟩
  have e : Entry_d M i a s := Classical.byContradiction fun n => no ⟨i,hi,ge,a,ha,ia,n⟩
  have ab := (readC i b).mp (law i b ib) a e
  exact KP.mem_irrefl_d kp b (((hw.isOrdinal kp).mem hb).transitive a ab b ba)

theoremₛ loc_upper_bound (ub : BoundAt_d pairs w c) (h : M.Domain) :
    ∃ X, M.CardinalLessOrEqual pairs X c ∧
      (∀ f, M.mem f X → M.IsSetFunctionFromTo pairs f w w) ∧
        ∀ s, Slalom_d pairs w h s → ∃ f, M.mem f X ∧ ¬ Caught_d pairs w f s := by
  obtain_dep ⟨X,cap,fn,unb⟩ := ub.2.1
  refine ⟨X,cap,fn,fun s sl => ?_⟩
  obtain_dep ⟨g,hg,bound⟩ := slot_bound Z hw sl
  obtain_dep ⟨f,hf,bad⟩ := unb g hg
  exact ⟨f,hf,fun caught => bad (bound f (fn f hf) caught)⟩

theoremₛ loc_lower_dom (dom : DomAt_d pairs w c) (h : M.Domain)
    {μ} (lt : M.mem μ c) : BelowLocDom_d pairs w h μ := by
  intro X size family
  obtain_dep ⟨Y,space⟩ := ZF.exists_functionSpace zf pairs w w
  let ρ := (Definable.nilEnv w).push w
  let φ : BinarySchema 1 := { code := closedₛ slotBound_m (.bound 2) (.bound 1) .newest }
  have read s g : φ.denote ρ s g ↔ SlotBound_d pairs w s g :=
    readₛ slotBound_sat_l pairs Z.1 ((ρ.push s).push g) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := Y) (by
    intro s hs
    obtain_dep ⟨g,hg,bound⟩ := slot_bound Z hw (family s hs)
    exact ⟨g,(space g).mpr hg,(read s g).mpr bound⟩)
  obtain_dep ⟨A,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have cap := CountableSupport.small_range Z (dom.1.1.mem lt) size fn.1 fn.2.1 ran
  obtain_dep ⟨f,hf,esc⟩ := dom.2.2 μ lt A cap (by
    intro g hg
    obtain_dep ⟨s,e⟩ := (ran g).mp hg
    exact (space g).mp (fn.output_mem_of_pairMember e))
  refine ⟨f,hf,?_⟩
  intro s hs caught
  obtain_dep ⟨g,_,e⟩ := fn.2.2 s hs
  exact esc g ((ran g).mpr ⟨s,e⟩) ((read s g).mp (law s g e) f hf caught)

theoremₛ captured_small (id : ∀ i, M.mem i w → Entry_d M i i h)
    (small : Localization.CapturesSmall_d pairs w c) {μ} (lt : M.mem μ c) :
    BelowLocBound_d pairs w h μ := by
  intro X size family
  obtain_dep ⟨s,⟨Y,py,fn,width⟩,all⟩ := small μ lt X size family
  obtainₛ t,graph,edge := ⟪i,x ∈ w | ∃ a, entry_sat_l(i,a,s) ∧ x ∈ a⟫ using pairs
  refine ⟨t,⟨graph,?_⟩,?_⟩
  · intro i hi
    obtain_dep ⟨a,ha,ia⟩ := fn.2.2 i hi
    refine ⟨i,hi,id i hi,a,(py a).mp ha,width i a ia,fun x hx => ⟨?_,?_⟩⟩
    · exact fun xa => (edge i x).mpr ⟨hi,hx,a,ia,xa⟩
    intro e
    obtain_dep ⟨_,_,b,ib,xb⟩ := (edge i x).mp e
    exact (fn.1.2 i b a ib ia) ▸ xb
  intro f hf bad
  apply bad
  intro missed
  obtain_dep ⟨k,hk,tail⟩ := all f hf
  obtain_dep ⟨i,hi,ki,x,hx,ix,no⟩ :=
    (cofinal_iff Z hw (fun i => ∃ x, M.mem x w ∧ Entry_d M i x f ∧ ¬ Entry_d M i x t)).mp
      missed k hk
  obtain_dep ⟨a,_,ia⟩ := fn.2.2 i hi
  exact no ((edge i x).mpr ⟨hi,hx,a,ia,tail i hi ki a x ia ix⟩)

end Iteration
end InfinitaryCombinatorics.Forcing.Boolean
