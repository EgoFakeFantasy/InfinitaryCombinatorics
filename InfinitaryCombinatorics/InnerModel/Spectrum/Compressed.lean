import InfinitaryCombinatorics.InnerModel.Spectrum.PullScale
import InfinitaryCombinatorics.InnerModel.Spectrum.UltraLength
import InfinitaryCombinatorics.InnerModel.Spectrum.LargeDomain

/-! # Compress a progressive family to a sorted set of labels

Use the actual range, including every label on the large initial
segment, with the identity as its increasing enumeration. Thus the
ordinary representation predicate applies with no extra sorting
assumption on the original product.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w μ δ θ D R b l G V : M.Domain}

theoremₛ reduceFactors (low : Labels I w μ D b) (prog : Progressive I D b)
    (co : Unbounded I μ b) (ran : M.IsRangeOf I R b)
    (edge : ∀ i r, M.PairMember I i r l ↔ M.mem i R ∧ i = r)
    (fn : M.IsSetFunctionFromTo I l R R) :
    M.MemberSubset R μ ∧ Labels I w μ R l ∧ Sorted I l ∧ Unbounded I μ l ∧ Progressive I R l := by
  have sub : M.MemberSubset R μ := fun r m =>
    ((ran r).mp m).elim fun _ ir => low.1.output_mem_of_pairMember ir
  refine ⟨sub, ⟨fn.mono_target_l I sub, ?_⟩, ?_, ?_, ?_⟩
  · intro i r ir
    obtain_dep ⟨m, rfl⟩ := (edge i r).mp ir
    obtain_dep ⟨j, ji⟩ := (ran i).mp m
    exact low.2 j i ji
  · intro i j r s ij ir js
    obtain rfl := ((edge i r).mp ir).2
    obtain rfl := ((edge j s).mp js).2
    exact ij
  · intro ξ xm
    obtain_dep ⟨i, r, ir, xr⟩ := co ξ xm
    exact ⟨r, r, (edge r r).mpr ⟨(ran r).mpr ⟨i, ir⟩, rfl⟩, xr⟩
  intro i r ir
  obtain_dep ⟨m, rfl⟩ := (edge i r).mp ir
  obtain_dep ⟨j, ji⟩ := (ran i).mp m
  obtain_dep ⟨d, di, size⟩ := prog j i ji
  exact ⟨d, di, ZF.range_size_l I Z ((low.2 j i ji).2.1.1.mem di) size low.1 ran⟩

theoremₛ sortedScale (law : PpLaw I) (hw : M.IsOmega w)
    (cm : M.IsCardinal I μ) (cf : M.IsCofinality I δ μ) (dm : M.mem δ μ)
    (next : M.IsHartogsNumber I θ μ) (sub : M.MemberSubset R μ)
    (lab : Labels I w μ R l) (sorted : Sorted I l) (co : Unbounded I μ l)
    (prog : Progressive I R l) (space : Space I μ R l G)
    (image : Maximal_d R V) (sees : Sees I μ l V) :
    ViaScale I V G θ := by
  obtain_dep ⟨t, inf, reg, _, sc⟩ := ultraLength C hw cm cf dm lab space image sees
  obtain_dep ⟨i, r, ir, _⟩ := co δ dm
  have rm := lab.1.output_mem_of_pairMember ir
  have cr := (lab.2 i r ir).1.1
  obtain_dep ⟨d, dr, ⟨_, rd⟩⟩ := prog i r ir
  obtainₛ _, inc := ⟪d ↪ r⟫ using I via cr.1.transitive d dr
  have size := ZF.exists_compositionInjection Z I rd inc
  have hit := (law w μ δ θ r t hw cm cf dm next cr rm).mp
    ⟨inf, reg, R, l, V, G, sub, size, lab, sorted, co, prog, image.1, image.2.1, sees, space, sc⟩
  exact hit.2 ▸ sc

theoremₛ scaleFromPP (law : PpLaw I) {κ X a F U}
    (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (ultra : Maximal_d X U) (du : M.mem D U) (cut : Below I X a μ D)
    (acc : Accumulates I a μ) (sees : Sees I μ a U)
    (next : M.IsHartogsNumber I θ μ) : ViaScale I U F θ := by
  obtainₛ b, res := ⟪a ↾ D⟫ using I via Z
  obtain_dep ⟨low, co⟩ := restrictLabels C lab cut acc res
  obtain_dep ⟨cm, δ, dm, cf⟩ := (singular C lab prog acc cut low co).1
  have pr : Progressive I D b := by
    obtainₛ _, dx := ⟪D ↪ X⟫ using I via (ultra.1.1 D du)
    intro i r ir
    obtain_dep ⟨v, vr, ⟨_, g⟩⟩ := prog i r ((res.2 i r).mp ir).2
    exact ⟨v, vr, ZF.exists_compositionInjection Z I dx g⟩
  obtainₛ R, ran := ⟪ranₛ(b)⟫ via Z, low.1
  have bn : M.IsSetFunctionFromTo I b D R := by
    refine ⟨low.1.1, low.1.2.1, ?_⟩
    intro i m
    obtain_dep ⟨r, _, ir⟩ := low.1.2.2 i m
    exact ⟨r, (ran r).mpr ⟨i, ir⟩, ir⟩
  obtain_dep ⟨l, ln, edge⟩ := fn0_identity_l K R
  obtain_dep ⟨sub, labels, sorted, unb, pro⟩ :=
    reduceFactors C low pr co ran (l := l) edge (fn0_function_l K ln)
  obtain_dep ⟨V, image, proj⟩ := imageUltra C ultra du bn
  have ev := imageSees C ultra image proj lab.1.1 res sees (l := l) edge
  obtain_dep ⟨G, sp⟩ := spaceExists C μ R l
  have sc := sortedScale C law hw cm cf dm next sub labels sorted unb pro sp image ev
  obtain_dep ⟨H, hs⟩ := spaceExists C μ D b
  obtain_dep ⟨S, chain⟩ := pullScale C cm.1 low pr bn ran edge hs sp proj sc
  exact restore C hw ord cm.1 lab space ultra.1 du res low hs chain

end InfinitaryCombinatorics.DoddJensen.Spectrum
