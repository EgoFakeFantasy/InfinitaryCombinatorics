import InfinitaryCombinatorics.InnerModel.StarTests

/-! # The bounding number is at most the cofinality of the dominating number

Cut a dominating family into small pieces along a cofinal sequence.
Choose one real escaping each piece. A common eventual upper bound
for these reals would itself escape the whole dominating family.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Escape / escape_m (w R i g) in M using I :=
  ⟪∀ B, Formula.satisfies_orderedPairMem_iff(i,B,R) → ∀ f ∈ B, ¬ Ev_le_d(w,g,f)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w N b d δ : M.Domain}

theoremₛ bounding_le_cof (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (cb : M.IsCardinal I b) (hb : Ev_b_d I w N b) (hd : Ev_d_d I w N d)
    (cf : M.IsCofinality I δ d) : M.MemberSubset b δ := by
  rcases KP.ordinal_trichotomy_l K cb.1 cf.1.1 with eq | bd | db
  · exact eq ▸ fun _ m => m
  · exact cf.1.1.transitive b bd
  obtain_dep ⟨F, dom, _, index⟩ := hd.1
  obtain_dep ⟨q, seq⟩ := cf.hasCofinalSequence
  obtain_dep ⟨L, range, high⟩ := seq.isLimit.2.2
  obtain_dep ⟨_, R, fn, small, cover⟩ := cf_cut_family_l I Z seq.isSetFunctionFromTo index (by
    intro j jd
    obtain_dep ⟨x, xl, jx⟩ := (high j).mp jd
    obtain_dep ⟨i, ix⟩ := (range x).mp xl
    exact ⟨i, x, ix, jx⟩)
  let φ : BinarySchema 2 := ⟨closedₛ escape_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases w (fun _ => R), fun _ => w⟩
  have read i g : φ.denote ρ i g ↔ Escape I w R i g := readₛ escape_sat_l I Z.1 ..
  obtain_dep ⟨G, gn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := δ) (Y := N) (by
    intro i id
    obtain_dep ⟨B, _, ib⟩ := fn.2.2 i id
    obtain_dep ⟨bf, a, ad, size⟩ := small i B ib
    obtain_dep ⟨g, m, miss⟩ := ev_not_dominating_l I hd ad (fun x h => dom.1 x (bf x h)) size
    refine ⟨g, m, (read i g).mpr ?_⟩
    intro B' ib'
    obtain rfl := fn.1.2 i B B' ib ib'
    exact miss)
  obtainₛ U, ran := ⟪ranₛ(G)⟫ via Z, gn
  have sub : M.MemberSubset U N := fun x m =>
    ((ran x).mp m).elim fun _ p => gn.output_mem_of_pairMember p
  have size := ZF.range_size_l I Z cf.1.1
    (ZF.exists_inclusionInjection Z I (source := δ) (fun _ m => m)) gn ran
  obtain_dep ⟨h, hn, bound⟩ := ev_small_bound_l I hb db sub size
  obtain_dep ⟨f, ff, hf⟩ := dom.2 h hn
  obtain_dep ⟨i, B, ib, fb⟩ := cover f ff
  obtain_dep ⟨g, _, ig⟩ := gn.2.2 i (fn.input_mem_of_pairMember ib)
  exact ((read i g).mp (pick i g ig) B ib f fb (ev_le_trans_l I K hw
    ((sp h).mp hn) ((sp f).mp (dom.1 f ff)) (bound g ((ran g).mpr ⟨i, ig⟩)) hf)).elim

theoremₛ d_cof_uncountable (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (hd : Ev_d_d I w N d) (cf : M.IsCofinality I δ d) : M.mem w δ := by
  obtain_dep ⟨b, cb, hb⟩ := ev_b_exists_l I C hw sp
  exact bounding_le_cof C hw sp cb hb hd cf w (ev_b_gt_omega_l I Z hw sp cb.1 hb)

end InfinitaryCombinatorics.DoddJensen.Tables
