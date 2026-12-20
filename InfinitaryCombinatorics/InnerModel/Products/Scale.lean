import InfinitaryCombinatorics.InnerModel.Products.Cofinal
import InfinitaryCombinatorics.InnerModel.Products.Diagonal
import YesMetaZFC.SetTheory.FunctionRetraction
import YesMetaZFC.SetTheory.Card.InfiniteBound

/-! # One internal recursion on μ⁺

Enumerate a cofinal family, with repetitions if necessary. At each
stage bound both the range of the actual history and the enumerated
section. The Hartogs characterization supplies the size bound on every
proper initial segment. All choices are made by the object model.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Next / next_m (μ a F e R g) in M using I :=
  ⟪g ∈ F ∧
    (∀ j f, Formula.satisfies_orderedPairMem_iff(j,f,R) → TailLt(μ,a,f,g)) ∧
    ∀ i f, Formula.satisfies_isDomain_iff(i,R) → Formula.satisfies_orderedPairMem_iff(i,f,e) →
      TailLt(μ,a,f,g)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w μ X a F H θ δ e i R : M.Domain}

theoremₛ enumerate (hw : M.IsOmega w) (directed : Directed I μ a F)
    (co : Cofinal I μ a F H) (size : M.CardinalLessOrEqual I H θ) :
    ∃ e, M.IsSetFunctionFromTo I e θ F ∧ ∀ g, M.mem g H → ∃ j, M.PairMember I j g e := by
  obtain_dep ⟨z, empty, _⟩ := hw.1.1
  obtain_dep ⟨f, m, _⟩ := directed z (fun t tz => (empty t tz).elim)
    (ZF.exists_inclusionInjection Z I (fun t tz => (empty t tz).elim))
  obtain_dep ⟨_, inj⟩ := size
  obtain_dep ⟨E, fn, back⟩ := ZF.injection_retract_l I Z inj co.1 m
  refine ⟨E, fn, ?_⟩
  intro g gh
  obtain_dep ⟨j, _, gj⟩ := inj.1.2.2 g gh
  exact ⟨j, back g j gj⟩

theoremₛ nextExists (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w μ)
    (next : M.IsHartogsNumber I θ μ) (directed : Directed I μ a F)
    (fn : M.IsSetFunctionFromTo I e θ F) (it : M.mem i θ)
    (history : M.IsSetFunctionFromTo I R i F) : ∃ g, Next I μ a F e R g := by
  obtain_dep ⟨p, pf, ip⟩ := fn.2.2 i it
  obtainₛ U, ran := ⟪ranₛ(R)⟫ via Z, history
  obtainₛ V, one := ⟪{p}⟫ via Z
  obtainₛ B, un := ⟪U ∪ V⟫ via Z
  have inB x : M.mem x B ↔ M.mem x U ∨ x = p :=
    (un x).trans (or_congr_right (one x))
  have size := ZF.range_size_l I Z inf.1.1 ((next.2 i (next.1.mem it)).mp it) history ran
  have small := ZF.infinite_insert_l I Z hw inf size inB
  have sub : M.MemberSubset B F := by
    intro x xb
    rcases (inB x).mp xb with xu | rfl
    · obtain_dep ⟨_, h⟩ := (ran x).mp xu
      exact history.output_mem_of_pairMember h
    exact pf
  obtain_dep ⟨g, gf, high⟩ := directed B sub small
  refine ⟨g, gf, fun j f jf => high f ((inB f).mpr (Or.inl ((ran f).mpr ⟨j, jf⟩))), ?_⟩
  intro j f dom jf
  have same := history.2.1.eq Z.1 dom
  have eq := fn.1.2 i p f ip (same.symm ▸ jf)
  exact high f ((inB f).mpr (Or.inr eq.symm))

/-- The scale constructions for label tails and for an ultrafilter
both choose a section after inspecting the entire previous sequence.
All values are in the given product F, even at a nonstandard stage. -/
theoremₛ chooseSections {n : Nat} (hw : M.IsOmega w) (ord : M.IsOrdinal θ)
    (φ : BinarySchema n) (ρ : Env M n)
    (typed : ∀ R g, φ.denote ρ R g → M.mem g F)
    (choose : ∀ i R, M.mem i θ → M.IsSetFunctionFromTo I R i F → ∃ g, φ.denote ρ R g) :
    ∃ S, M.IsSetFunctionFromTo I S θ F ∧ ∀ j g, M.PairMember I j g S →
      ∃ R, M.IsRestrictionOf I R S j ∧ φ.denote ρ R g := by
  have typedSeq i R (rs : M.IsRecursiveSequence I (φ.denote ρ) R i) :
      M.IsSetFunctionFromTo I R i F := by
    refine ⟨rs.1.2.1, rs.1.2.2, ?_⟩
    intro j ji
    obtain_dep ⟨f, jf⟩ := (rs.1.2.2 j).mp ji
    obtain_dep ⟨r, _, h⟩ := rs.2 j ji f jf
    exact ⟨f, typed r f h, jf⟩
  obtain_dep ⟨S, seq⟩ := ZFC.transfinite_dependent_choice_l I C hw ord φ ρ
    (fun i R it rs => choose i R it (typedSeq i R rs))
  have fn := typedSeq θ S seq
  exact ⟨S, fn, fun j g jg => seq.2 j (fn.input_mem_of_pairMember jg) g jg⟩

theoremₛ scaleOfCofinal (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w μ)
    (next : M.IsHartogsNumber I θ μ) (lab : Labels I w μ X a) (space : Space I μ X a F)
    (directed : Directed I μ a F) (co : Cofinal I μ a F H)
    (size : M.CardinalLessOrEqual I H θ) : Scale I μ a F θ := by
  obtain_dep ⟨E, en, onto⟩ := enumerate C hw directed co size
  let φ : BinarySchema 4 := ⟨closedₛ next_m (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨Fin.cases μ (Fin.cases a (Fin.cases F (fun _ => E))), fun _ => μ⟩
  have read r g : φ.denote ρ r g ↔ Next I μ a F E r g := readₛ next_sat_l I ..
  obtain_dep ⟨S, fn, pick⟩ := chooseSections C hw next.1 φ ρ (F := F)
    (fun r g h => ((read r g).mp h).1) (by
      intro i R it history
      obtain_dep ⟨g, step⟩ := nextExists C hw inf next directed en it history
      exact ⟨g, (read R g).mpr step⟩)
  have step j g (jg : M.PairMember I j g S) :
      ∃ R, M.IsRestrictionOf I R S j ∧ Next I μ a F E R g := by
    obtain_dep ⟨R, rr, hg⟩ := pick j g jg
    exact ⟨R, rr, (read R g).mp hg⟩
  refine ⟨S, fn, ?_, ?_⟩
  · intro i j f g ij fi jg
    obtain_dep ⟨R, rr, r⟩ := step j g jg
    exact r.2.1 i f ((rr.2 i f).mpr ⟨ij, fi⟩)
  intro f fm
  obtain_dep ⟨p, ph, fp⟩ := co.2 f fm
  obtain_dep ⟨j, jp⟩ := onto p ph
  have jt := en.input_mem_of_pairMember jp
  obtain_dep ⟨g, gf, jg⟩ := fn.2.2 j jt
  obtain_dep ⟨R, rr, r⟩ := step j g jg
  have dom := (rr.isSetFunctionFromTo fn (next.1.transitive j jt)).2.1
  exact ⟨j, g, jg, transitive C inf.1.1 lab ((space p).mp (co.1 p ph))
    ((space g).mp gf) fp (r.2.2 j p dom jp)⟩

theoremₛ valueOfInclusion (law : InclusionLaw I) (hw : M.IsOmega w)
    (cm : M.IsCardinal I μ) (cf : M.IsCofinality I δ μ) (dm : M.mem δ μ)
    (next : M.IsHartogsNumber I θ μ) (small : Smaller I X μ)
    (lab : Labels I w μ X a) : Value I μ X a θ := by
  have wm := dj_singular_uncountable_l Z hw (μ := μ) ⟨cm, δ, dm, cf⟩
  have inf : M.IsInfiniteCardinal I w μ :=
    ⟨cm, ZF.exists_inclusionInjection Z I (cm.1.transitive w wm)⟩
  obtain_dep ⟨F, space⟩ := spaceExists C μ X a
  have upper := diagonalUpper C hw cf dm lab space
  obtain_dep ⟨H, size, co⟩ := smallCofinal C law hw ⟨cm, wm⟩ cf next small lab space
  exact ⟨F, space, upper, scaleOfCofinal C hw inf next lab space upper co size⟩

end InfinitaryCombinatorics.DoddJensen.Products
