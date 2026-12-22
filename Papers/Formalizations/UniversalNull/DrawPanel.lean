import Formalizations.UniversalNull.PullbackState

/-! A single family of finite samples in the extension. The maps
are assigned disjoint cylinders by a ground-model injection. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {A B C E H J K Y U G S z F L W N O : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples

variable (M : Structure.{u}) in
set_predicate Draw_d / draw_m (A X H f j W) in M :=
  ⟪∃ h ∈ H, preimage_sat_l(A,h,X,W) ∧ ∀ g ∈ H, ∀ i, entry_sat_l(g,i,f) →
    i ⊆ j → i ∉ j → Formula.satisfies_extensionalEq_iff_eq(g,h)⟫

theoremₛ draw_panel (hw : M.IsOmega w) (nonempty : ∃ h, M.mem h H)
    (small : M.CardinalLessOrEqual pairs H w)
    (states : ∀ h, M.mem h H → ∀ W, Preimage_d M A h X W → State_d pairs A R z W) :
    ∃ J I L F, M.IsPowerSetOf J w ∧ Trials_d pairs w J I L ∧ Panel_d pairs A R z J F ∧
      (∀ j W, ent j W F → ∃ h, M.mem h H ∧ Preimage_d M A h X W) ∧
      ∀ h, M.mem h H → ∀ a, M.mem a A → ∀ x, M.mem x X → ent a x h →
        ∃ n, M.mem n w ∧ Frequent_d pairs L F n a := by
  obtain_dep ⟨f,fn,inj⟩ := small
  obtainₛ J,pj := ⟪𝒫(w)⟫
  obtainₛ Q,pow := ⟪𝒫(A)⟫
  obtain_dep ⟨I,L,trials,levels,filt⟩ := cube_trials Z hw pj
  let η := ((((Definable.nilEnv w).push A).push X).push H).push f
  let φ : BinarySchema 4 := {
    code := closedₛ draw_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have spec j W : φ.denote η j W ↔ Draw_d M A X H f j W :=
    readₛ draw_sat_l M Z.1 ((η.push j).push W) (.bound 5) (.bound 4) (.bound 3) (.bound 2)
      (.bound 1) .newest
  obtain_dep ⟨F,ff,law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := J) (Y := Q) (by
    intro j _
    suffices ∃ h, M.mem h H ∧ ∀ g, M.mem g H → ∀ i, ent g i f →
        M.MemberSubset i j → ¬ M.mem i j → g = h by
      obtain_dep ⟨h,hh,unique⟩ := this
      obtainₛ W,cut := ⟪a ∈ A | ∃ x ∈ X, entry_sat_l(a,x,h)⟫
      exact ⟨W,(pow W).mpr fun a ha => ((cut a).mp ha).1,(spec j W).mpr ⟨h,hh,cut,unique⟩⟩
    by_cases exists' : ∃ h, M.mem h H ∧ ∃ i, ent h i f ∧ M.MemberSubset i j ∧ ¬ M.mem i j
    · obtain_dep ⟨h,hh,i,hi,ij,no⟩ := exists'
      refine ⟨h,hh,?_⟩
      intro g _ l gl lj miss
      rcases (hw.isOrdinal kp).compare_eq_l Z.1 (fn.output_mem_of_pairMember hi)
          (fn.output_mem_of_pairMember gl) with rfl | u | u
      · exact inj g h i gl hi
      · exact (no (lj i u)).elim
      exact (miss (ij l u)).elim
    obtain_dep ⟨h,hh⟩ := nonempty
    exact ⟨h,hh,fun g hg i gi ij no => (exists' ⟨g,hg,i,gi,ij,no⟩).elim⟩)
  have read j W (jw : ent j W F) := (spec j W).mp (law j W jw)
  refine ⟨J,I,L,F,pj,trials,⟨Q,pow,ff,?_⟩,?_,?_⟩
  · intro j W jw
    obtain_dep ⟨h,hh,cut,_⟩ := read j W jw
    exact states h hh W cut
  · intro j W jw
    obtain_dep ⟨h,hh,cut,_⟩ := read j W jw
    exact ⟨h,hh,cut⟩
  intro h hh a ha x hx ax
  obtain_dep ⟨i,hi,fi⟩ := fn.2.2 h hh
  apply cylinder_frequency Z hw pj levels filt hi
  intro j hj ij no
  obtain_dep ⟨W,_,jw⟩ := ff.2.2 j hj
  obtain_dep ⟨g,_,cut,unique⟩ := read j W jw
  exact ⟨W,jw,(cut a).mpr ⟨ha,x,hx,(unique h hh i fi ij no) ▸ ax⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
