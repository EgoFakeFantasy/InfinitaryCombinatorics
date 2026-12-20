import InfinitaryCombinatorics.InnerModel.Tables.PaddedTable
import InfinitaryCombinatorics.InnerModel.Tables.WidthLower
import InfinitaryCombinatorics.InnerModel.StarSupports

/-! # The cofinality of the actual table order -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w N D κ t : M.Domain}

theoremₛ rowsOfBlocks (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (wk : M.MemberSubset w κ) (pow : M.IsPowerSetOf D κ) (inf : M.IsInfiniteCardinal I w t)
    (dom : Ev_dom_size_d I w N t) (cov : Blocks I κ w t) : RowBound I w D t := by
  obtain_dep ⟨z, _, zw⟩ := hw.1.1
  obtain_dep ⟨P, ps, base⟩ := numberBlocks C (s := w) wk (wk z zw) inf.1.1 cov
  obtain_dep ⟨H, good, hs⟩ := dom
  obtainₛ A, ax := ⟪P × H⟫ using I via Z
  obtainₛ B, bx := ⟪A × w⟫ using I via Z
  have aSize := ZF.infinite_product_l I Z hw inf ps hs ax
  have size := ZF.infinite_product_l I Z hw inf aSize inf.2 bx
  have params r (rb : M.mem r B) :
      ∃ p g b, M.mem p P ∧ M.mem g H ∧ M.mem b w ∧ Parameters I r p g b := by
    obtain_dep ⟨q, qa, b, bw, pair⟩ := (bx r).mp rb
    obtain_dep ⟨p, pp, g, gh, pg⟩ := (ax q).mp qa
    exact ⟨p, g, b, pp, gh, bw, q, pg, pair⟩
  let φ : BinarySchema 2 := ⟨closedₛ fromTriple_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases w (fun _ => D), fun _ => w⟩
  have read r S : φ.denote ρ r S ↔ FromTriple I w D r S := readₛ fromTriple_sat_l I Z.1 ..
  obtain_dep ⟨F, small, images, onto⟩ := map_family C inf.1.1 size φ ρ (by
    intro r rb
    obtain_dep ⟨p, g, b, pp, gh, bw, q, pg, qb⟩ := params r rb
    obtain_dep ⟨S, table⟩ := tableFor_exists C hw pow (base.2.1 p pp)
      ((sp g).mp (good.1 g gh)) bw
    refine ⟨S, (read r S).mpr ?_⟩
    rintro p' g' b' ⟨q', pg', qb'⟩
    obtain ⟨rfl, rfl⟩ := I.injective qb qb'
    obtain ⟨rfl, rfl⟩ := I.injective pg pg'
    exact table)
  refine ⟨F, small, ?_, ?_⟩
  · intro S sf
    obtain_dep ⟨r, rb, val⟩ := images S sf
    obtain_dep ⟨p, g, b, _, _, _, arg⟩ := params r rb
    exact tableFor_row C ((read r S).mp val p g b arg)
  intro T row
  obtain_dep ⟨Y, support, sub, count⟩ := support_exists C hw pow row
  obtain_dep ⟨p, pp, list⟩ := base.2.2 (KP.mem_irrefl_d K w) Y sub count
  obtain_dep ⟨f, fn, width⟩ := width_function C hw sp row support list
  obtain_dep ⟨g, gh, le⟩ := good.2 f fn
  obtain_dep ⟨b, bw, test⟩ := dominatesTable C (D := D) hw ((sp f).mp fn)
    ((sp g).mp (good.1 g gh)) width le
  obtain ⟨q, pg⟩ := I.total p g
  obtain ⟨r, qb⟩ := I.total q b
  have rb := (bx r).mpr ⟨q, (ax q).mpr ⟨p, pp, g, gh, pg⟩, b, bw, qb⟩
  obtain_dep ⟨S, sf, val⟩ := onto r rb
  exact ⟨S, sf, test S ((read r S).mp val p g b ⟨q, pg, qb⟩)⟩

theoremₛ rowBound_iff (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (wk : M.MemberSubset w κ) (pow : M.IsPowerSetOf D κ) (inf : M.IsInfiniteCardinal I w t) :
    RowBound I w D t ↔ Ev_dom_size_d I w N t ∧ Blocks I κ w t :=
  ⟨fun h => ⟨dominatingOfRows C hw sp wk pow inf.1.1 h, blocksOfRows C hw wk pow inf.1.1 h⟩,
    fun h => rowsOfBlocks C hw sp wk pow inf h.1 h.2⟩

end InfinitaryCombinatorics.DoddJensen.Tables
