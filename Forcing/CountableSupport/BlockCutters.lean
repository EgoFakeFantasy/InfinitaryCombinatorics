import BlockTests
import CountableBounds

/-! Spaced cutters handle a countable initial segment of the functions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BlockSplitting
variable {w X N b B R D V J F K H G L i y x n j a f g z h k m c Y S P A δ γ α : M.Domain}

variable (M : Structure.{u}) in
private set_predicate Point_d / point_m (c x f i a) in M :=
  ⟪i ∈ a ∧ color_sat_l(c,x,a) ∧ ∃ j, entry_sat_l(i,j,f) ∧ a ∈ j⟫

/-- A cutter for g cannot meet the same colour in all intervals
specified by a function f strictly dominated by g. Otherwise we could
choose later points of that colour below f and split a monochromatic set. -/
theoremₛ cutter_misses (hw : M.IsOmega w)
    (ff : M.IsSetFunctionFromTo pairs f w w) (fg : M.IsSetFunctionFromTo pairs g w w)
    (lt : Strict_d M w f g) (cut : Cutter_d pairs w g x)
    (hit : ∀ i j, Entry_d M i j f → Hits_d M c x i j) : False := by
  let ρ := (((Definable.nilEnv w).push c).push x).push f
  let φ : BinarySchema 3 := {
    code := closedₛ point_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i a : φ.denote ρ i a ↔ Point_d M c x f i a :=
    readₛ point_sat_l M Z.1 ((ρ.push i).push a)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨t,ft,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨j,hj,ij⟩ := ff.2.2 i hi
    obtain_dep ⟨a,aj,ia,color⟩ := hit i j ij
    exact ⟨a,(hw.isOrdinal kp).transitive j hj a aj,(rel i a).mpr ⟨ia,color,j,ij,aj⟩⟩)
  have strict : Strict_d M w t g := by
    obtain_dep ⟨n,hn,after⟩ := lt
    refine ⟨n,hn,fun i hi ni a y ia iy => ?_⟩
    obtain_dep ⟨_,_,j,ij,aj⟩ := (rel i a).mp (law i a ia)
    exact ((hw.isOrdinal kp).mem (fg.output_mem_of_pairMember iy)).transitive j
      (after i hi ni j y ij iy) a aj
  obtainₛ Y,mem := ⟪a ∈ w | color_sat_l(c,x,a)⟫
  have split := cut.2 t Y ft strict (by
    intro i a ia
    obtain ⟨lt,color,_⟩ := (rel i a).mp (law i a ia)
    exact ⟨lt,(mem a).mpr ⟨ft.output_mem_of_pairMember ia,color⟩⟩)
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨⟨a,ha,_,ax⟩,b,hb,_,notx⟩ := split o ho
  exact notx (((mem b).mp hb).2.mp (((mem a).mp ha).2.mpr ax))

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Task_d / task_m (w J α x) in M using I :=
  ⟪∃ g, Formula.satisfies_isFunctionFromTo_iff(g,w,w) ∧ cutter_sat_l(w,g,x) ∧
    ∀ f i, entry_sat_l(f,i,J) → i ∈ α → strict_sat_l(w,f,g)⟫

/-- A cutter at stage α handles the functions with rank strictly
below α. The stage can be empty. -/
theoremₛ task (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w)
    (space : M.IsFunctionSpace pairs N w w) (inj : M.IsSetInjectionFromTo pairs J N k)
    (ha : M.mem α k) : ∃ x, Task_d pairs w J α x := by
  obtainₛ D,mem := ⟪f ∈ N | ∃ i ∈ α, entry_sat_l(f,i,J)⟫
  obtainₛ I,rest := ⟪J ↾ D⟫ using pairs
  have small : M.CardinalLessOrEqual pairs D α := by
    refine ⟨I,⟨rest.isSetFunction inj.1.1,?_,?_⟩,?_⟩
    · exact rest.isDomainOf inj.1.2.1 (fun f hf => ((mem f).mp hf).1)
    · intro f hf
      obtain_dep ⟨_,i,hi,fi⟩ := (mem f).mp hf
      exact ⟨i,hi,(rest.2 f i).mpr ⟨hf,fi⟩⟩
    exact fun f g i fi gi => inj.2 f g i ((rest.2 f i).mp fi).2 ((rest.2 g i).mp gi).2
  obtain_dep ⟨g,fg,bound⟩ := countable_bounds Z hw one α D ha small
    (fun f hf => (space f).mp ((mem f).mp hf).1)
  obtain_dep ⟨x,cut⟩ := cutter Z hw fg
  exact ⟨x,g,fg,cut,fun f i fi hi => bound f
    ((mem f).mpr ⟨inj.1.input_mem_of_pairMember fi,i,hi,fi⟩)⟩

end BlockSplitting

end InfinitaryCombinatorics.CountableSupport
