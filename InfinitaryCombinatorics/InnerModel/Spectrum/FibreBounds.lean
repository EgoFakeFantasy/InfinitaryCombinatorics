import InfinitaryCombinatorics.InnerModel.Spectrum.PartialImage

/-! # Bounding each fibre before pulling a scale back

For a fixed section on D, take the range of all its values. At label
r the range has size less than r, so its part below r has a strict
bound. This works even when the labels on D repeat arbitrarily.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate FibreBound / fibreBound_m (T r v) in M using I :=
  ⟪v ∈ r ∧ ∀ x ∈ T, x ∈ r → x ∈ v⟫

set_predicate Pulled / pulled_m (b S j g) in M using I :=
  ⟪∃ f, Formula.satisfies_orderedPairMem_iff(j,f,S) ∧
    ∀ i r x, Formula.satisfies_orderedPairMem_iff(i,r,b) →
      Formula.satisfies_orderedPairMem_iff(i,x,g) → Formula.satisfies_orderedPairMem_iff(r,x,f)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w μ D R b l G H h S j : M.Domain}

theoremₛ fibreBounds (ord : M.IsOrdinal μ) (lab : Labels I w μ D b) (prog : Progressive I D b)
    (ran : M.IsRangeOf I R b) (edge : ∀ i r, M.PairMember I i r l ↔ M.mem i R ∧ i = r)
    (sp : Space I μ R l G) (row : Section I μ D b h) :
    ∃ f, M.mem f G ∧ ∀ i r x y, M.PairMember I i r b → M.PairMember I i x h →
      M.PairMember I r y f → M.mem x y := by
  obtainₛ T, image := ⟪ranₛ(h)⟫ via Z, row.1
  let φ : BinarySchema 1 := ⟨closedₛ fibreBound_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => T, fun _ => T⟩
  have read r v : φ.denote ρ r v ↔ FibreBound T r v := readₛ fibreBound_sat_l ..
  obtain_dep ⟨f, fn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := R) (Y := μ) (by
    intro r rr
    obtain_dep ⟨i, ir⟩ := (ran r).mp rr
    have reg := (lab.2 i r ir).2
    obtain_dep ⟨d, dr, size⟩ := prog i r ir
    obtain_dep ⟨v, vr, high⟩ := boundInside C reg dr
      (ZF.range_size_l I Z (reg.1.1.mem dr) size row.1 image)
    exact ⟨v, ord.transitive r (lab.1.output_mem_of_pairMember ir) v vr, (read r v).mpr ⟨vr, high⟩⟩)
  refine ⟨f, (sp f).mpr ⟨fn, ?_⟩, ?_⟩
  · intro i r x ir ix
    obtain rfl := ((edge i r).mp ir).2
    exact ((read i x).mp (pick i x ix)).1
  intro i r x y ir ix ry
  exact ((read r y).mp (pick r y ry)).2 x ((image x).mpr ⟨i, ix⟩) (row.2 i r x ir ix)

theoremₛ pullLevel (bn : M.IsSetFunctionFromTo I b D R)
    (edge : ∀ i r, M.PairMember I i r l ↔ M.mem i R ∧ i = r)
    (space : Space I μ D b H) (sp : Space I μ R l G)
    {t} (fn : M.IsSetFunctionFromTo I S t G) (jt : M.mem j t) :
    ∃ g, M.mem g H ∧ Pulled I b S j g := by
  obtain_dep ⟨f, fm, jf⟩ := fn.2.2 j jt
  have row := (sp f).mp fm
  obtainₛ g, gn, graph := ⟪f ∘ b⟫ via bn, row.1
  have back i r x (ir : M.PairMember I i r b) (ix : M.PairMember I i x g) :
      M.PairMember I r x f := by
    obtain_dep ⟨_, s, is', sx⟩ := (graph i x).mp ix
    exact bn.1.2 i s r is' ir ▸ sx
  refine ⟨g, (space g).mpr ⟨gn, ?_⟩, f, jf, back⟩
  intro i r x ir ix
  exact row.2 r r x ((edge r r).mpr ⟨bn.output_mem_of_pairMember ir, rfl⟩) (back i r x ir ix)

end InfinitaryCombinatorics.DoddJensen.Spectrum
