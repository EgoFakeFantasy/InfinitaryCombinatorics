import InfinitaryCombinatorics.InnerModel.Spectrum.FibreBounds

/-! # Pulling a scale back from the distinct factors

The given ultrafilter U lives on the original carrier. The pulled
sections are defined on the large domain of b. Intersection with this
domain was handled by the projection lemma.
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
variable {w μ D R b l G H U V t : M.Domain}

/-- Fill each occurrence of a label with the value at that label. -/
theoremₛ pullScale (ord : M.IsOrdinal μ) (lab : Labels I w μ D b)
    (prog : Progressive I D b) (bn : M.IsSetFunctionFromTo I b D R)
    (ran : M.IsRangeOf I R b) (edge : ∀ i r, M.PairMember I i r l ↔ M.mem i R ∧ i = r)
    (space : Space I μ D b H) (sp : Space I μ R l G)
    (proj : Projects I b U V) (sc : ViaScale I V G t) : ViaScale I U H t := by
  obtain_dep ⟨S, fn, inc, co⟩ := sc
  let φ : BinarySchema 2 := ⟨closedₛ pulled_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases b (fun _ => S), fun _ => S⟩
  have read j g : φ.denote ρ j g ↔ Pulled I b S j g := readₛ pulled_sat_l I ..
  obtain_dep ⟨T, tn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := t) (Y := H) (by
    intro j jt
    obtain_dep ⟨g, gm, eq⟩ := pullLevel C bn edge space sp fn jt
    exact ⟨g, gm, (read j g).mpr eq⟩)
  have step j g (jg : M.PairMember I j g T) := (read j g).mp (pick j g jg)
  refine ⟨T, tn, ?_, ?_⟩
  · intro i j f g ij fi gj
    obtain_dep ⟨y, iy, sy⟩ := step i f fi
    obtain_dep ⟨z, jz, sz⟩ := step j g gj
    obtain_dep ⟨B, bv, high⟩ := inc i j y z ij iy jz
    obtain_dep ⟨A, au, inside⟩ := proj B bv
    refine ⟨A, au, ?_⟩
    intro k km x v kx kv
    obtain_dep ⟨r, rb, kr⟩ := inside k km
    exact high r rb x v (sy k r x kr kx) (sz k r v kr kv)
  intro h hm
  obtain_dep ⟨f, fm, bound⟩ := fibreBounds C ord lab prog ran edge sp ((space h).mp hm)
  obtain_dep ⟨j, y, jy, B, bv, high⟩ := co f fm
  obtain_dep ⟨A, au, inside⟩ := proj B bv
  obtain_dep ⟨g, gm, jg⟩ := tn.2.2 j (fn.input_mem_of_pairMember jy)
  obtain_dep ⟨z, jz, sz⟩ := step j g jg
  obtain rfl := fn.1.2 j y z jy jz
  refine ⟨j, g, jg, A, au, ?_⟩
  intro i im x v ix iv
  obtain_dep ⟨r, rb, ir⟩ := inside i im
  obtain_dep ⟨u, _, ru⟩ := ((sp f).mp fm).1.2.2 r (bn.output_mem_of_pairMember ir)
  have uv := high r rb u v ru (sz i r v ir iv)
  exact (ord.mem (((space g).mp gm).1.output_mem_of_pairMember iv)).transitive u uv x
    (bound i r x u ir ix ru)

end InfinitaryCombinatorics.DoddJensen.Spectrum
