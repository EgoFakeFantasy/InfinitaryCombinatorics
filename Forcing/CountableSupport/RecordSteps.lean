import RecordDigits

/-! Bounding the digits of a complete splitting extension at every node. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace GroupwiseTrees
open YesMetaZFC.SetTheory.Descriptive YesMetaZFC.SetTheory.Combinatorics
open Characteristics.Groupwise
variable {w A T B R S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)

/-- A complete segment from s to another splitting node v.
The first digit is above a. Every digit of v is below b. -/
set_predicate Step_d / step_m (w p s a b) in M using I :=
  ⟪∃ m ∈ w, a ∈ m ∧ ∃ u ∈ p, fseq_end_sat_l(w,u,s,m) ∧
    ∃ v ∈ p, u ⊆ v ∧ Miller.split_sat_l(w,p,v) ∧
      ∀ j x, entry_sat_l(j,x,v) → x ∈ b⟫

private set_predicate Schedule_d / schedule_m (w p s f) in M using I :=
  ⟪∀ a b, entry_sat_l(a,b,f) → step_sat_l(w,p,s,a,b)⟫

end

private theoremₛ schedule (hw : M.IsOmega w) (pos : Pruning pairs w A T B R S)
    (hp : M.mem p A) (split : Miller.Split_d pairs w p s) :
    ∃ f, M.IsSetFunctionFromTo pairs f w w ∧ Schedule_d pairs w p s f := by
  have tr := tree Z pos hp
  let ρ := (((Definable.nilEnv w).push w).push p).push s
  let φ : BinarySchema 3 := {
    code := closedₛ step_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel a b : φ.denote ρ a b ↔ Step_d pairs w p s a b :=
    readₛ step_sat_l pairs Z.1 ((ρ.push a).push b)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro a ha
    obtain_dep ⟨m,hm,am,u,hu,app⟩ := split a ha
    obtain_dep ⟨v,hv,uv,vs⟩ := tr.2.2 u hu
    obtain_dep ⟨b,hb,bd⟩ := BaireCategory.word_bound Z hw pos.miller.1 (tr.1.1 v hv)
    exact ⟨b,hb,(rel a b).mpr ⟨m,hm,am,u,hu,app,v,hv,uv,vs,bd⟩⟩)
  exact ⟨f,fn,fun a b ab => (rel a b).mp (law a b ab)⟩

/-- One internal bound for the costs at every splitting node. -/
theoremₛ costs (hw : M.IsOmega w) (pos : Pruning pairs w A T B R S) (hp : M.mem p A) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ ∀ s, M.mem s p → Miller.Split_d pairs w p s →
      ∃ k, M.mem k w ∧ ∀ a b, M.mem k a → Entry_d M a b g → Step_d pairs w p s a b := by
  obtainₛ D,mem := ⟪s ∈ p | Miller.split_sat_l(w,p,s)⟫ using pairs
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  obtain_dep ⟨i,hi⟩ := ZF.countable_fseq_l pairs zf hw refl pos.miller.1
  have sub : M.MemberSubset D S := fun s hs => (tree Z pos hp).1.1 s ((mem s).mp hs).1
  obtain_dep ⟨j,hj⟩ := ZF.exists_inclusionInjection zf pairs sub
  have count := ZF.exists_compositionInjection zf pairs hj hi
  obtain_dep ⟨N,space⟩ := ZF.exists_functionSpace zf pairs w w
  let ρ := ((Definable.nilEnv w).push w).push p
  let φ : BinarySchema 2 := {
    code := closedₛ schedule_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel s f : φ.denote ρ s f ↔ Schedule_d pairs w p s f :=
    readₛ schedule_sat_l pairs Z.1 ((ρ.push s).push f)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := D) (Y := N) (by
    intro s hs
    obtain_dep ⟨f,ff,sch⟩ := schedule Z hw pos hp ((mem s).mp hs).2
    exact ⟨f,(space f).mpr ff,(rel s f).mpr sch⟩)
  obtainₛ U,ran := ⟪ranₛ(J)⟫
  obtain_dep ⟨l,one⟩ := ZF.exists_hartogsNumber zf pairs w
  have o := hw.isOrdinal kp
  obtain_dep ⟨g,fg,bd⟩ := countable_bounds Z hw one w U ((one.2 w o).mpr refl)
    (small_range Z o count fn.1 fn.2.1 ran) (by
      intro f hu
      obtain_dep ⟨s,sf⟩ := (ran f).mp hu
      exact (space f).mp (fn.output_mem_of_pairMember sf))
  refine ⟨g,fg,fun s hs split => ?_⟩
  obtain_dep ⟨f,hf,sf⟩ := fn.2.2 s ((mem s).mpr ⟨hs,split⟩)
  obtain_dep ⟨k,hk,below⟩ := bd f ((ran f).mpr ⟨s,sf⟩)
  refine ⟨k,hk,fun a b ka ab => ?_⟩
  have ha := fg.input_mem_of_pairMember ab
  obtain_dep ⟨c,_,ac⟩ := ((space f).mp hf).2.2 a ha
  obtain_dep ⟨m,hm,am,u,hu,app,v,hv,uv,vs,low⟩ := (rel s f).mp (law s f sf) a c ac
  exact ⟨m,hm,am,u,hu,app,v,hv,uv,vs,fun j x jx =>
    (o.mem (fg.output_mem_of_pairMember ab)).transitive c (below a ha ka c b ac ab) x (low j x jx)⟩

end GroupwiseTrees
end InfinitaryCombinatorics.CountableSupport
