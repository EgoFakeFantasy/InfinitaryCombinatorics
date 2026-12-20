import InfinitaryCombinatorics.InnerModel.Spectrum.Labels

/-! # Extending partial sections and reading the result on a filter member -/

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

set_predicate Patch / patch_m (a D f i x) in M using I :=
  ⟪(∀ r, Formula.satisfies_orderedPairMem_iff(i,r,a) → x ∈ r) ∧
    (i ∈ D → Formula.satisfies_orderedPairMem_iff(i,x,f))⟫

set_predicate Agrees / agrees_m (D f g) in M using I :=
  ⟪∀ i ∈ D, ∀ x, Formula.satisfies_orderedPairMem_iff(i,x,g) →
    Formula.satisfies_orderedPairMem_iff(i,x,f)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ X a F μ D f g b U y t : M.Domain}

theoremₛ extend (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (space : Space I κ X a F)
    (valid : ∀ i, M.mem i D → ∀ r, M.PairMember I i r a →
      ∃ x, M.mem x r ∧ M.PairMember I i x f) :
    ∃ g, M.mem g F ∧ Agrees I D f g := by
  let φ : BinarySchema 3 :=
    ⟨closedₛ patch_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases a (Fin.cases D (fun _ => f)), fun _ => f⟩
  have read i x : φ.denote ρ i x ↔ Patch I a D f i x := readₛ patch_sat_l I ..
  obtain_dep ⟨p, fn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := X) (Y := κ) (by
    intro i ix
    obtain_dep ⟨r, rk, ir⟩ := lab.1.2.2 i ix
    have entry : ∃ x, M.mem x r ∧ (M.mem i D → M.PairMember I i x f) := by
      by_cases id : M.mem i D
      · obtain_dep ⟨x, xr, edge⟩ := valid i id r ir
        exact ⟨x, xr, fun _ => edge⟩
      obtain_dep ⟨x, xr⟩ := nonemptyCoordinate C hw lab ir
      exact ⟨x, xr, fun h => (id h).elim⟩
    obtain_dep ⟨x, xr, edge⟩ := entry
    exact ⟨x, ord.transitive r rk x xr, (read i x).mpr ⟨fun s is' =>
      lab.1.1.2 i r s ir is' ▸ xr, edge⟩⟩)
  have bound i x (h : M.PairMember I i x p) := (read i x).mp (pick i x h)
  exact ⟨p, (space p).mpr ⟨fn, fun i r x ir ix => (bound i x ix).1 r ir⟩,
    fun i id x ix => (bound i x ix).2 id⟩

theoremₛ viaAgree (fil : IsFilter_d X U) (du : M.mem D U)
    (first : Agrees I D f g) (last : Agrees I D y t) (lt : ViaLt I U f y) :
    ViaLt I U g t := by
  obtain_dep ⟨Y, yu, high⟩ := lt
  obtain_dep ⟨B, bu, bd, by'⟩ := fil.2.2.2 D Y du yu
  exact ⟨B, bu, fun i ib x z ix iz => high i (by' i ib) x z
    (first i (bd i ib) x ix) (last i (bd i ib) z iz)⟩

end InfinitaryCombinatorics.DoddJensen.Spectrum
