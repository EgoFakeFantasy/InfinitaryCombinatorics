import BlockCutters
import OmegaTwo

/-! A CH family with only countably many exceptions to each colour test. -/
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

/-- Past the rank of f, every cutter in the enumeration handles f.
Thus a subfamily meeting a common colour in all the intervals of f
is contained in the range of a countable restriction. -/
theoremₛ thin_range (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w)
    (lim : M.IsLimitOrdinal k)
    (space : M.IsFunctionSpace pairs N w w) (inj : M.IsSetInjectionFromTo pairs J N k)
    (fn : M.IsSetFunctionFromTo pairs F k P)
    (law : ∀ i x, Entry_d M i x F → Task_d pairs w J i x)
    (ran : M.IsRangeOf pairs X F) : Thin_d pairs w X := by
  intro c _ Y sub bad
  obtain_dep ⟨f,ff,test⟩ := endpoints Z bad
  obtain_dep ⟨i,hi,fi⟩ := inj.1.2.2 f ((space f).mpr ff)
  obtain_dep ⟨j,hj,ij⟩ := lim.2.2 i hi
  obtainₛ L,rest := ⟪F ↾ j⟫ using pairs
  have funL := rest.isSetFunction fn.1
  have domL := rest.isDomainOf fn.2.1 (one.1.transitive.memberSubset hj)
  obtainₛ S,range := ⟪ranₛ(L)⟫
  apply small_subset Z _ (small_range Z (hw.isOrdinal kp)
    ((one.2 j (one.1.mem hj)).mp hj) funL domL range)
  intro x hx
  obtain_dep ⟨a,ax⟩ := (ran x).mp (sub x hx)
  refine (range x).mpr ⟨a,(rest.2 a x).mpr ⟨?_,ax⟩⟩
  rcases one.1.wellOrder.linear.compare a (fn.input_mem_of_pairMember ax) i hi with eq | lt | gt
  · exact (Z.1.eq_of_same_members a i eq).symm ▸ ij
  · exact (one.1.mem hj).transitive i ij a lt
  obtain_dep ⟨g,fg,cut,upper⟩ := law a x ax
  exact (cutter_misses Z hw ff fg (upper f i fi gt) cut
    (fun r t e => test r t e x hx)).elim

/-- Under CH the ground contains an uncountable family of size at
most ℵ₁ satisfying both interval tests. No recursion on external ordinals
is needed. The ranks come from an injection of the function space. -/
theoremₛ family (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w)
    (py : M.IsPowerSetOf P w) (ch : M.IsCardinalOf pairs k P) :
    ∃ X, M.CardinalLessOrEqual pairs X k ∧ ¬ M.CardinalLessOrEqual pairs X w ∧
      (∀ x, M.mem x X → M.MemberSubset x w) ∧ Thin_d pairs w X := by
  obtain_dep ⟨γ,two⟩ := ZF.exists_hartogsNumber zf pairs k
  obtain_dep ⟨_,seq⟩ := (successor_facts Z hw one two).2.2.2.1.hasCofinalSequence
  have lim := seq.isLimitOrdinal
  obtain_dep ⟨N,space⟩ := ZF.exists_functionSpace zf pairs w w
  obtain_dep ⟨f,hf⟩ := function_space_bound Z hw py space
  obtain_dep ⟨g,hg⟩ := ch.2.symm zf pairs
  obtain_dep ⟨J,inj⟩ := ZF.exists_compositionInjection zf pairs hf hg.1
  let ρ := ((Definable.nilEnv w).push w).push J
  let φ : BinarySchema 2 := {
    code := closedₛ task_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i x : φ.denote ρ i x ↔ Task_d pairs w J i x :=
    readₛ task_sat_l pairs Z.1 ((ρ.push i).push x)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,rule⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := k) (Y := P) (by
    intro i hi
    obtain_dep ⟨x,a,fa,cut,all⟩ := task Z hw one space inj hi
    exact ⟨x,(py x).mpr cut.1,(rel i x).mpr ⟨a,fa,cut,all⟩⟩)
  have law i x (ix : Entry_d M i x F) := (rel i x).mp (rule i x ix)
  obtainₛ X,ran := ⟪ranₛ(F)⟫
  have sub : ∀ x, M.mem x X → M.MemberSubset x w := by
    intro x hx
    obtain_dep ⟨i,ix⟩ := (ran x).mp hx
    exact (py x).mp (fn.output_mem_of_pairMember ix)
  refine ⟨X,small_range Z one.1 (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
    fn.1 fn.2.1 ran,?_,sub,thin_range Z hw one lim space inj fn law ran⟩
  intro count
  apply (Mathias.countable_unsplit Z hw count).not_splitting
  refine ⟨sub,?_⟩
  intro Y yw big
  obtain_dep ⟨t,ft,hit⟩ := later_point Z (show InfiniteReal_d M w Y from ⟨yw,big⟩)
  obtain_dep ⟨i,hi,ti⟩ := inj.1.2.2 t ((space t).mpr ft)
  obtain_dep ⟨j,hj,ij⟩ := lim.2.2 i hi
  obtain_dep ⟨x,_,jx⟩ := fn.2.2 j hj
  obtain_dep ⟨a,_,cut,upper⟩ := law j x jx
  exact ⟨x,(ran x).mpr ⟨j,jx⟩,cut.2 t Y ft (upper t i ti ij) hit⟩

end BlockSplitting

end InfinitaryCombinatorics.CountableSupport
