import GroupwiseGaps
import DominatingCofinality

/-! Groupwise density is at most the cofinality of the dominating number. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Groupwise
open YesMetaZFC.SetTheory.Combinatorics

variable {w k P B X Y f g i j n m a b z s t D F H A L E R Q U V N d γ α β T v x y u c e r h l μ δ C : M.Domain}

section
variable (I : kpair_convention_l.Interpretation M)
private set_predicate CutGaps_d / cutGaps_m (w C i D) in M using I :=
  ⟪∃ B, entry_sat_l(i,B,C) ∧ ∀ Y, Y ∈ D ↔ gaps_sat_l(w,B,Y)⟫

private set_predicate Size_d / size_m (w g) in M using I :=
  ⟪∃ F, Formula.satisfies_cardinalLessOrEqual_iff(F,g) ∧ witness_sat_l(w,F)⟫
end

/-- A cofinal decomposition of a dominating family. No infinite
real lies in every row, since some function dominates a selector
of later points of that real. -/
theoremₛ cofinal_witness (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (space : M.IsFunctionSpace pairs N w w) (dn : Values.DomLeast_d pairs w d)
    (cf : M.IsCofinality pairs γ d) :
    ∃ F, M.CardinalLessOrEqual pairs F γ ∧ Witness_d pairs w F := by
  obtain ⟨dc,hd⟩ := (d_number Z hw space d).mp dn
  obtain_dep ⟨H,⟨sub,dom⟩,cap⟩ := hd.1
  obtain_dep ⟨L,seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨Q,C,fn,small,cover⟩ := cuts Z seq cap
  obtainₛ U,up := ⟪𝒫(P)⟫
  let ρ := ((Definable.nilEnv w).push w).push C
  let φ : BinarySchema 2 := {
    code := closedₛ cutGaps_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i D : φ.denote ρ i D ↔ CutGaps_d pairs w C i D :=
    readₛ cutGaps_sat_l pairs Z.1 ((ρ.push i).push D)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨A,af,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := γ) (Y := U) (by
    intro i hi
    obtain_dep ⟨B,_,ib⟩ := fn.2.2 i hi
    obtainₛ D,mem := ⟪Y ∈ P | gaps_sat_l(w,B,Y)⟫ using pairs
    exact ⟨D,(up D).mpr (fun Y hy => ((mem Y).mp hy).1),
      (rel i D).mpr ⟨B,ib,fun Y =>
        (mem Y).trans ⟨And.right,fun gap => ⟨(power Y).mpr gap.1.1,gap⟩⟩⟩⟩)
  obtainₛ F,ran := ⟪ranₛ(A)⟫
  have size := small_range Z cf.1.1 (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
    af.1 af.2.1 ran
  refine ⟨F,size,?_,?_⟩
  · intro D hd'
    obtain_dep ⟨i,id'⟩ := (ran D).mp hd'
    obtain_dep ⟨B,ib,mem⟩ := (rel i D).mp (law i D id')
    obtain_dep ⟨part,a,lt,le⟩ := small i B ib
    refine ⟨fun Y hy => ((mem Y).mp hy).1,fun Y hy X big below =>
      (mem X).mpr (hereditary Z hw ((mem Y).mp hy) big below),fun X big => ?_⟩
    obtain_dep ⟨Y,gap,blocks⟩ := thick_gaps Z hw space dc hd
      (fun f hf => sub f (part f hf)) lt le big
    exact ⟨Y,(mem Y).mpr gap,blocks⟩
  rintro ⟨X,big,all⟩
  obtain_dep ⟨g,fg,later⟩ := later_point Z ((Cone.infinite Z hw).mp big)
  obtain_dep ⟨f,hf,n,hn,le⟩ := dom g ((space g).mpr fg)
  obtain_dep ⟨i,B,ib,fb⟩ := cover f hf
  obtain_dep ⟨D,_,id'⟩ := af.2.2 i (fn.input_mem_of_pairMember ib)
  obtain_dep ⟨E,ie,mem⟩ := (rel i D).mp (law i D id')
  apply ((mem X).mp (all D ((ran D).mpr ⟨i,id'⟩))).2 f (fn.1.2 i B E ib ie ▸ fb)
  refine ⟨n,hn,fun m hm out b mb => ?_⟩
  obtain_dep ⟨t,ht,mt⟩ := fg.2.2 m hm
  obtain ⟨lt,tx⟩ := later m t mt
  exact ⟨t,tx,fun tm => KP.mem_irrefl_d kp t
    (((hw.isOrdinal kp).mem ht).transitive m lt t tm),le m hm out t b mt mb⟩

theoremₛ existence (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (space : M.IsFunctionSpace pairs N w w) : ∃ g, GAt_d pairs w g := by
  obtain_dep ⟨_,d,γ,_,dn,cf⟩ := bd_existence Z hw space
  let φ : UnarySchema 1 := { code := closedₛ size_m (.bound 1) .newest }
  let ρ := (Definable.nilEnv w).push w
  have rel g : φ.denote ρ g ↔ Size_d pairs w g :=
    readₛ size_sat_l pairs Z.1 (ρ.push g) (.bound 1) .newest
  exact least_size Z (W := Witness_d pairs w) φ ρ rel cf.1.1
    (cofinal_witness Z hw power space dn cf)

theoremₛ g_le_cf_d (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (space : M.IsFunctionSpace pairs N w w)
    (ga : GAt_d pairs w g) (dn : Values.DomLeast_d pairs w d)
    (cf : M.IsCofinality pairs γ d) : g = γ ∨ M.mem g γ := by
  rcases KP.ordinal_trichotomy_l kp ga.1.1 cf.1.1 with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  obtain_dep ⟨F,size,fail⟩ := cofinal_witness Z hw power space dn cf
  exact (ga.2.2 γ gt F size fail).elim

end Characteristics.Groupwise
end InfinitaryCombinatorics.CountableSupport
