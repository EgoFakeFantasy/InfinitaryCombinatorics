import InfinitaryCombinatorics.InnerModel.Spectrum.LeastCut

/-! # The least length of a cofinal list

First work with arbitrary lists. A short list is bounded by
diagonalization. Leastness will allow the recursion to replace a
cofinal list by an increasing one without changing its length.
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
set_predicate ListBound / listBound_m (U F t) in M using I :=
  ⟪∃ E, Formula.satisfies_isFunctionFromTo_iff(E,t,F) ∧
    ∀ f ∈ F, ∃ i g, Formula.satisfies_orderedPairMem_iff(i,g,E) ∧ ViaLt(U,f,g)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w μ δ X a U F t : M.Domain}

theoremₛ noShortList (ord : M.IsOrdinal μ) (space : Space I μ X a F)
    (fil : IsFilter_d X U) (proper : Proper_d U) (sees : Sees I μ a U)
    (directed : Directed I μ a F) (list : ListBound I U F t) :
    ¬ M.CardinalLessOrEqual I t μ := by
  intro le
  obtain_dep ⟨E, fn, top⟩ := list
  obtainₛ B, ran := ⟪ranₛ(E)⟫ via Z, fn
  have sub : M.MemberSubset B F :=
    fun g m => ((ran g).mp m).elim fun _ p => fn.output_mem_of_pairMember p
  obtain_dep ⟨f, fm, high⟩ := directed B sub (ZF.range_size_l I Z ord le fn ran)
  obtain_dep ⟨i, g, ig, fg⟩ := top f fm
  have gf := viaOfTail C sees (high _ ((ran g).mpr ⟨i, ig⟩))
  have row := (space f).mp fm
  exact viaIrrefl C fil proper row
    (viaTrans C ord fil ((space g).mp (fn.output_mem_of_pairMember ig)) row fg gf)

theoremₛ longList (ord : M.IsOrdinal μ) (space : Space I μ X a F)
    (fil : IsFilter_d X U) (proper : Proper_d U) (sees : Sees I μ a U)
    (directed : Directed I μ a F) (ot : M.IsOrdinal t) (list : ListBound I U F t) :
    M.mem μ t := by
  have no := noShortList C ord space fil proper sees directed list
  rcases KP.ordinal_trichotomy_l K ord ot with eq | m | m
  · subst t
    exact (no (ZF.exists_inclusionInjection Z I (fun _ h => h))).elim
  · exact m
  exact (no (ZF.exists_inclusionInjection Z I (ord.transitive t m))).elim

theoremₛ leastLength (cm : M.IsCardinal I μ)
    (wm : M.mem w μ) (space : Space I μ X a F)
    (fil : IsFilter_d X U) (proper : Proper_d U) (sees : Sees I μ a U)
    (directed : Directed I μ a F) :
    ∃ t, M.IsInfiniteCardinal I w t ∧ ListBound I U F t ∧
      ∀ i, M.mem i t → ¬ ListBound I U F i := by
  obtain_dep ⟨c, cc, e, bij⟩ := ZFC.cardinal_rep_l I C F
  have co : ListBound I U F c := by
    refine ⟨e, bij.1.1, ?_⟩
    intro f fm
    obtainₛ B, one := ⟪{f}⟫ via Z
    obtain_dep ⟨g, gm, high⟩ := directed B (fun i m => ((one i).mp m).symm ▸ fm)
      (singletonBound C one wm)
    obtain_dep ⟨j, _, jg⟩ := bij.2 g gm
    exact ⟨j, g, jg, viaOfTail C sees (high f ((one f).mpr rfl))⟩
  let φ : UnarySchema 2 := ⟨closedₛ listBound_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases U (fun _ => F), fun _ => F⟩
  have read s : φ.denote ρ s ↔ ListBound I U F s := readₛ listBound_sat_l I Z.1 ..
  obtain_dep ⟨t, ot, h, low⟩ := ZF.ordinal_min_l Z φ ρ cc.1 ((read c).mpr co)
  have least i (it : M.mem i t) (hi : ListBound I U F i) := low i it ((read i).mpr hi)
  have list := (read t).mp h
  have mt := longList C cm.1 space fil proper sees directed ot list
  refine ⟨t, ⟨⟨ot, ?_⟩, ZF.exists_inclusionInjection Z I
    (ot.transitive w (ot.transitive μ mt w wm))⟩, list, least⟩
  rintro j jt ⟨p, perm⟩
  obtain_dep ⟨E, fn, high⟩ := list
  obtainₛ Q, qn, graph := ⟪E ∘ p⟫ via perm.1.1, fn
  refine least j jt ⟨Q, qn, ?_⟩
  intro f fm
  obtain_dep ⟨k, g, kg, fg⟩ := high f fm
  obtain_dep ⟨i, ij, ik⟩ := perm.2 k (fn.input_mem_of_pairMember kg)
  exact ⟨i, g, (graph i g).mpr ⟨ij, k, ik, kg⟩, fg⟩

end InfinitaryCombinatorics.DoddJensen.Spectrum
