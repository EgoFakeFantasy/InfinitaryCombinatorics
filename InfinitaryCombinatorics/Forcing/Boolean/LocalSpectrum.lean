import InfinitaryCombinatorics.Forcing.Boolean.LocalWidths
import InfinitaryCombinatorics.Forcing.Boolean.CofinalityMinima
import LocalCountable
import RelationalMinima
import YesMetaZFC.SetTheory.Card.ChoiceCardinality

/-! Existence and bounds for both localization minima in arbitrary ZFC models. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values

namespace Iteration

variable {M : Structure.{1}} (Z : M.Models ZFC) {w k c P F : M.Domain} (hw : M.IsOmega w)
local_alias "pairs" => pairing Z
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
include Z hw


open WidthCoding InternalRelation
variable {h a b d : M.Domain}

omit hw in
theoremₛ countable_localization (width : M.IsSetFunctionFromTo pairs h w w)
    (grow : Diverges M w h) : BelowLocBound_d pairs w h w := by
  intro A size family
  obtain_dep ⟨s,graph,slots,hit⟩ := countable_slots Z width grow size family
  exact ⟨s,(slot_iff Z).mpr ⟨graph,slots⟩,fun f hf no => no ((caught_iff Z).mpr (hit f hf))⟩

theoremₛ slalom_size {A} (power : M.IsPowerSetOf P w) (cont : M.IsCardinalOf pairs c P)
    (sub : ∀ s, M.mem s A → Slalom_d pairs w h s) : M.CardinalLessOrEqual pairs A c := by
  obtainₛ W,prod := ⟪w × w⟫ using pairs
  obtainₛ Q,pq := ⟪𝒫(W)⟫
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ e => e)
  obtain_dep ⟨f,hf⟩ := ZF.countable_product_l pairs zf hw refl refl prod
  obtain_dep ⟨g,hg⟩ := ZF.power_injection_l pairs zf pq power hf
  have incl : M.MemberSubset A Q := by
    intro s hs
    have sl := sub s hs
    apply (pq s).mpr
    intro p hp
    obtain_dep ⟨n,x,nx⟩ := sl.1.1 p hp
    have both := sl.1.2 n x ⟨p,nx,hp⟩
    exact (prod p).mpr ⟨n,both.1,x,both.2,nx⟩
  obtain_dep ⟨i,hi⟩ := ZF.exists_inclusionInjection zf pairs incl
  obtain_dep ⟨j,hj⟩ := ZF.exists_compositionInjection zf pairs hi hg
  obtain_dep ⟨l,hl⟩ := cont.2.symm zf pairs
  exact ZF.exists_compositionInjection zf pairs hj hl.1

theoremₛ loc_dom_cap (width : M.IsSetFunctionFromTo pairs h w w)
    (grow : Diverges M w h) (power : M.IsPowerSetOf P w) (cont : M.IsCardinalOf pairs c P) :
    (locSystem pairs w h).Upper pairs c := by
  obtain_dep ⟨A,space⟩ := slalom_space Z (w := w) h
  refine ⟨A,slalom_size Z hw power cont (h := h) (fun s => (space s).mp),
    fun s => (space s).mp,fun f ff => ?_⟩
  obtain_dep ⟨X,unit⟩ := KP.exists_singleton kp f
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨i,fi,_⟩ := ZF.exists_constantFunction zf pairs (source := X) ho
  have small : M.CardinalLessOrEqual pairs X w :=
    ⟨i,fi,fun x y _ hx hy => ((unit x).mp (fi.input_mem_of_pairMember hx)).trans
      ((unit y).mp (fi.input_mem_of_pairMember hy)).symm⟩
  obtain_dep ⟨s,sl,all⟩ := countable_localization Z width grow X small
    (fun x hx => ((unit x).mp hx).symm ▸ ff)
  exact ⟨s,(space s).mpr sl,Classical.byContradiction (all f ((unit f).mpr rfl))⟩

omit hw in
private theoremₛ loc_minima (ub : BoundAt_d pairs w b)
    (up : (locSystem pairs w h).dual.Upper pairs b)
    (ord : M.IsOrdinal c) (cap : (locSystem pairs w h).Upper pairs c) :
    ∃ a e, LocBound_d pairs w h a ∧ LocDom_d pairs w h e := by
  let ρ := ((Definable.nilEnv w).push w).push h
  let φ : UnarySchema 2 := {
    code := closedₛ .neg (belowLocBound_m (.bound 2) (.bound 1) .newest) }
  let ψ : UnarySchema 2 := {
    code := closedₛ .neg (belowLocDom_m (.bound 2) (.bound 1) .newest) }
  have rb i : φ.denote ρ i ↔ (locSystem pairs w h).dual.Upper pairs i := by
    have r : φ.denote ρ i ↔ ¬ BelowLocBound_d pairs w h i :=
      not_congr (readₛ belowLocBound_sat_l pairs Z.1 (ρ.push i) (.bound 2) (.bound 1) .newest)
    exact r.trans ((below_iff (S := (locSystem pairs w h).dual)).not.trans not_not)
  have rd i : ψ.denote ρ i ↔ (locSystem pairs w h).Upper pairs i := by
    have r : ψ.denote ρ i ↔ ¬ BelowLocDom_d pairs w h i :=
      not_congr (readₛ belowLocDom_sat_l pairs Z.1 (ρ.push i) (.bound 2) (.bound 1) .newest)
    exact r.trans ((below_iff (S := locSystem pairs w h)).not.trans not_not)
  obtain_dep ⟨a,ha⟩ := exists_minimum Z φ ρ rb ub.1.1 up
  obtain_dep ⟨e,he⟩ := exists_minimum Z ψ ρ rd ord cap
  exact ⟨a,e,ha,he⟩

/-- Both least sizes exist. They lie on opposite sides of 𝔟 and 𝔡. -/
theoremₛ loc_spectrum (width : M.IsSetFunctionFromTo pairs h w w)
    (grow : Diverges M w h) (power : M.IsPowerSetOf P w) (cont : M.IsCardinalOf pairs c P)
    (ub : BoundAt_d pairs w b) (dom : DomAt_d pairs w d) :
    ∃ a e, LocBound_d pairs w h a ∧ LocDom_d pairs w h e ∧ M.mem w a ∧
      (a = b ∨ M.mem a b) ∧ (d = e ∨ M.mem d e) ∧ (e = c ∨ M.mem e c) := by
  have up : (locSystem pairs w h).dual.Upper pairs b := loc_upper_bound Z hw ub h
  have cap := loc_dom_cap Z hw width grow power cont
  obtain_dep ⟨a,e,ha,he⟩ := loc_minima Z ub up cont.1.1 cap
  have am : (locSystem pairs w h).dual.Minimum pairs a := ha
  have em : (locSystem pairs w h).Minimum pairs e := he
  have low : (locSystem pairs w h).dual.Below pairs w := countable_localization Z width grow
  have big : M.mem w a := Characteristics.large Z hw (minimum_iff.mp am)
    (fun A size ok => below_iff.mp low ⟨A,size,ok⟩)
  exact ⟨a,e,ha,he,big,am.le Z ub.1.1 up,em.ge Z dom.1.1
    (fun _ lt => loc_lower_dom Z hw dom h lt),em.le Z cont.1.1 cap⟩

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
