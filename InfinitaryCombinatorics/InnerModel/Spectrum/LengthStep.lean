import InfinitaryCombinatorics.InnerModel.Spectrum.LeastLength

/-! # Bounding a proper initial segment of the least list

A missed section bounds the history weakly in the ultraproduct.
One strict upper bound for it and the next requested section suffices.
Only this comparison uses the ultrafilter dichotomy.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

variable (I : kpair_convention_l.Interpretation M) in
set_predicate ListStep / listStep_m (U F E R g) in M using I :=
  ⟪g ∈ F ∧
    (∀ j f, Formula.satisfies_orderedPairMem_iff(j,f,R) → ViaLt(U,f,g)) ∧
    ∀ j f, Formula.satisfies_isDomain_iff(j,R) → Formula.satisfies_orderedPairMem_iff(j,f,E) →
      ViaLt(U,f,g)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w μ X a U F t E R i f g h : M.Domain}

theoremₛ weakStrict (ord : M.IsOrdinal μ) (ultra : Maximal_d X U)
    (sf : Section I μ X a f) (sg : Section I μ X a g) (sh : Section I μ X a h)
    (weak : ¬ ViaLt I U f g) (strict : ViaLt I U f h) : ViaLt I U g h := by
  obtainₛ B, sep := ⟪i ∈ X | ∀ x y, Formula.satisfies_orderedPairMem_iff(i,x,f) →
    Formula.satisfies_orderedPairMem_iff(i,y,g) → x ∈ y⟫ via Z using I
  obtain_dep ⟨D, du, miss⟩ := alternative C ultra (B := B) (fun i m => ((sep i).mp m).1)
    (fun bu => weak ⟨B, bu, fun i m => ((sep i).mp m).2⟩)
  obtain_dep ⟨A, au, high⟩ := strict
  obtain_dep ⟨Y, yu, yd, ya⟩ := ultra.1.2.2.2 D A du au
  refine ⟨Y, yu, ?_⟩
  intro j jy y z jy' jz
  have jx := ultra.1.1 Y yu j jy
  obtain_dep ⟨x, xm, jx'⟩ := sf.1.2.2 j jx
  have xz := high j (ya j jy) x z jx' jz
  rcases ord.compare_eq_l Z.1 xm (sg.1.output_mem_of_pairMember jy') with eq | xy | yx
  · exact eq ▸ xz
  · refine (miss j (yd j jy) ((sep j).mpr ⟨jx, ?_⟩)).elim
    intro b c jb jc
    obtain rfl := sf.1.1.2 j x b jx' jb
    obtain rfl := sg.1.1.2 j y c jy' jc
    exact xy
  exact (ord.mem (sh.1.output_mem_of_pairMember jz)).transitive x xz y yx

theoremₛ listStepExists (hw : M.IsOmega w) (cm : M.IsCardinal I μ)
    (wm : M.mem w μ) (space : Space I μ X a F)
    (ultra : Maximal_d X U) (sees : Sees I μ a U)
    (directed : Directed I μ a F) (fn : M.IsSetFunctionFromTo I E t F)
    (it : M.mem i t) (no : ¬ ListBound I U F i) (history : M.IsSetFunctionFromTo I R i F) :
    ∃ g, ListStep I U F E R g := by
  have missed : ∃ f, M.mem f F ∧ ∀ j p, M.PairMember I j p R → ¬ ViaLt I U f p := by
    refine Classical.byContradiction fun fail => no ⟨R, history, ?_⟩
    intro f fm
    exact Classical.byContradiction fun stuck =>
      fail ⟨f, fm, fun j p jp fp => stuck ⟨j, p, jp, fp⟩⟩
  obtain_dep ⟨f, fm, weak⟩ := missed
  obtain_dep ⟨p, pm, ip⟩ := fn.2.2 i it
  obtainₛ A, one := ⟪{f}⟫ via Z
  obtainₛ B, two := ⟪{p}⟫ via Z
  obtainₛ L, un := ⟪A ∪ B⟫ via Z
  have member x : M.mem x L ↔ M.mem x A ∨ x = p :=
    (un x).trans (or_congr_right (two x))
  have inf : M.IsInfiniteCardinal I w μ :=
    ⟨cm, ZF.exists_inclusionInjection Z I (cm.1.transitive w wm)⟩
  have size := ZF.infinite_insert_l I Z hw inf (singletonBound C one wm) member
  have sub : M.MemberSubset L F := by
    intro x m
    rcases (member x).mp m with xa | rfl
    · exact ((one x).mp xa).symm ▸ fm
    exact pm
  obtain_dep ⟨g, gm, bound⟩ := directed L sub size
  have fg := viaOfTail C sees (bound f ((member f).mpr (Or.inl ((one f).mpr rfl))))
  refine ⟨g, gm, fun j y jy => weakStrict C cm.1 ultra ((space f).mp fm)
    ((space y).mp (history.output_mem_of_pairMember jy)) ((space g).mp gm)
    (weak j y jy) fg, ?_⟩
  intro j y dom jy
  have same := history.2.1.eq Z.1 dom
  have eq := fn.1.2 i p y ip (same.symm ▸ jy)
  exact viaOfTail C sees (bound y ((member y).mpr (Or.inr eq.symm)))

end InfinitaryCombinatorics.DoddJensen.Spectrum
