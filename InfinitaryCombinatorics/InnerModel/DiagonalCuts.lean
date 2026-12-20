import InfinitaryCombinatorics.InnerModel.StrictFamilies
import YesMetaZFC.SetTheory.FinitaryHigh

/-! # The diagonal at a singular base

Index a proposed small family by ordinals below κ. At cut a take only
blocks whose index is in a and whose size is at most |a|. Their union
is small. A single function on κ chooses a point outside each such
union. Both the indices and the choice function are sets in the model.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate AtCut / atCut_m (F Y a) in M using I :=
  ⟪(∃ i ∈ a, Formula.satisfies_orderedPairMem_iff(Y,i,F)) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(Y,a)⟫

set_predicate Outside / outside_m (F P a x) in M using I :=
  ⟪∀ Y ∈ P, AtCut(F,Y,a) → x ∉ Y⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w κ P F a b Y : M.Domain}

theoremₛ AtCut.mono (h : AtCut I F Y a) (ab : M.MemberSubset a b) :
    AtCut I F Y b := by
  obtain_dep ⟨⟨i, ia, e⟩, _, g⟩ := h
  obtainₛ _, inc := ⟪a ↪ b⟫ using I via ab
  exact ⟨⟨i, ab i ia, e⟩, ZF.exists_compositionInjection Z I g inc⟩

theoremₛ entersCut (lim : M.IsLimitOrdinal κ) (index : M.IsSetInjectionFromTo I F P κ)
    (yp : M.mem Y P) (size : Smaller I Y κ) :
    ∃ a, M.mem a κ ∧ AtCut I F Y a := by
  obtain_dep ⟨i, ik, e⟩ := index.1.2.2 Y yp
  obtain_dep ⟨b, bk, _, g⟩ := size
  have both : ∃ a, M.mem a κ ∧ M.mem i a ∧ M.mem b a := by
    rcases lim.1.compare_eq_l Z.1 ik bk with eq | ib | bi
    · obtain_dep ⟨a, ak, ia⟩ := lim.2.2 i ik
      exact ⟨a, ak, ia, eq ▸ ia⟩
    · obtain_dep ⟨a, ak, ba⟩ := lim.2.2 b bk
      exact ⟨a, ak, (lim.1.mem ak).transitive b ba i ib, ba⟩
    obtain_dep ⟨a, ak, ia⟩ := lim.2.2 i ik
    exact ⟨a, ak, ia, (lim.1.mem ak).transitive i ia b bi⟩
  obtain_dep ⟨a, ak, ia, ba⟩ := both
  obtainₛ _, inc := ⟪b ↪ a⟫ using I via ((lim.1.mem ak).transitive b ba)
  exact ⟨a, ak, ⟨i, ia, e⟩, ZF.exists_compositionInjection Z I g inc⟩

theoremₛ avoidCut (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w κ)
    (index : M.IsSetInjectionFromTo I F P κ) (ak : M.mem a κ) :
    ∃ x, M.mem x κ ∧ Outside I F P a x := by
  obtainₛ R, read := ⟪Y ∈ P | AtCut(F,Y,a)⟫ via Z using I
  have sub : M.MemberSubset R P := fun Y m => ((read Y).mp m).1
  obtainₛ f, part := ⟪F ↾ R⟫ using I via Z
  have fn := part.isSetFunctionFromTo index.1 sub
  have count : M.CardinalLessOrEqual I R a := by
    refine ⟨f, ⟨fn.1, fn.2.1, ?_⟩, fun Y B i yi bi =>
      index.2 Y B i ((part.2 _ _).mp yi).2 ((part.2 _ _).mp bi).2⟩
    intro Y m
    obtain_dep ⟨i, ia, yi⟩ := ((read Y).mp m).2.1
    exact ⟨i, ia, (part.2 _ _).mpr ⟨m, yi⟩⟩
  obtain_dep ⟨ν, vk, inf, av, _⟩ := ZF.common_cardinal_l I Z card.1.1 card.2 ak ak
  have grow {B} (h : M.CardinalLessOrEqual I B a) : M.CardinalLessOrEqual I B ν := by
    obtain ⟨_, g⟩ := h
    obtain ⟨_, j⟩ := av
    exact ZF.exists_compositionInjection Z I g j
  obtainₛ U, un := ⟪⋃R⟫ via Z
  have small := ZFC.infinite_union_l I C hw inf (grow count) un
    (fun Y m => grow ((read Y).mp m).2.2)
  apply Classical.byContradiction
  intro fail
  have contained : M.MemberSubset κ U := by
    intro x xk
    apply Classical.byContradiction
    intro xm
    exact fail ⟨x, xk, fun Y yp cut xy => xm ((un x).mpr
      ⟨Y, (read Y).mpr ⟨yp, cut⟩, xy⟩)⟩
  obtainₛ _, inc := ⟪κ ↪ U⟫ using I via contained
  obtain ⟨_, j⟩ := small
  exact ZF.cardinal_not_le_member_l I Z card.1 vk (ZF.exists_compositionInjection Z I inc j)

theoremₛ chooseOutside (hw : M.IsOmega w) (card : M.IsUncountableCardinal I w κ)
    (index : M.IsSetInjectionFromTo I F P κ) :
    ∃ g, M.IsSetFunctionFromTo I g κ κ ∧
      ∀ a x, M.PairMember I a x g → Outside I F P a x := by
  let φ : BinarySchema 2 :=
    ⟨closedₛ outside_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => P), fun _ => F⟩
  have read a x : φ.denote ρ a x ↔ Outside I F P a x := readₛ outside_sat_l I Z.1 ..
  obtain_dep ⟨g, fn, graph⟩ := ZFC.uniformize_formula_l I C φ ρ (X := κ) (Y := κ) (by
    intro a ak
    obtain_dep ⟨x, xk, out⟩ := avoidCut C hw card index ak
    exact ⟨x, xk, (read a x).mpr out⟩)
  exact ⟨g, fn, fun a x ax => (read a x).mp (graph a x ax)⟩

end InfinitaryCombinatorics.DoddJensen
