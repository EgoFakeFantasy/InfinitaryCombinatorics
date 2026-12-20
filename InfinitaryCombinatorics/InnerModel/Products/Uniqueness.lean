import InfinitaryCombinatorics.InnerModel.Products.FilterScale
import InfinitaryCombinatorics.InnerModel.Products.Bounds

/-! # Uniqueness of regular scale lengths

If S were shorter, choose an index of T above each of its values.
Regularity gives a single bound j on these indices. Cofinality of S
then gives a strict cycle through T(j).
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Products
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Above / above_m (U S T i j) in M using I :=
  ⟪∃ f g, Formula.satisfies_orderedPairMem_iff(i,f,S) ∧
    Formula.satisfies_orderedPairMem_iff(j,g,T) ∧ ViaLt(U,f,g)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {μ X a F U θ τ S T : M.Domain}

theoremₛ notShorter (ord : M.IsOrdinal μ) (space : Space I μ X a F)
    (fil : IsFilter_d X U) (proper : Proper_d U)
    (s : Chain I U F θ S) (t : Chain I U F τ T) (reg : M.IsCofinality I τ τ)
    (lt : M.mem θ τ) : False := by
  let φ : BinarySchema 3 :=
    ⟨closedₛ above_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases U (Fin.cases S (fun _ => T)), fun _ => U⟩
  have read i j : φ.denote ρ i j ↔ Above I U S T i j := readₛ above_sat_l I ..
  obtain_dep ⟨q, fn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := θ) (Y := τ) (by
    intro i im
    obtain_dep ⟨f, fm, fi⟩ := s.1.2.2 i im
    obtain_dep ⟨j, g, gj, fg⟩ := t.2.2 f fm
    exact ⟨j, t.1.input_mem_of_pairMember gj, (read i j).mpr ⟨f, g, fi, gj, fg⟩⟩)
  obtainₛ B, ran := ⟪ranₛ(q)⟫ via Z, fn
  have small := ZF.range_size_l I Z (reg.1.1.mem lt)
    (ZF.exists_inclusionInjection Z I (source := θ) (fun _ h => h)) fn ran
  obtain_dep ⟨v, vm, high⟩ := boundInside C reg lt small
  obtain_dep ⟨h, hm, vh⟩ := t.1.2.2 v vm
  obtain_dep ⟨i, f, fi, hf⟩ := s.2.2 h hm
  obtain_dep ⟨j, jm, ij⟩ := fn.2.2 i (s.1.input_mem_of_pairMember fi)
  obtain_dep ⟨f', g, fi', gj, fg⟩ := (read i j).mp (pick i j ij)
  obtain rfl := s.1.1.2 i f f' fi fi'
  have gh := t.2.1 j v g h (high j ((ran j).mpr ⟨i, ij⟩) jm) gj vh
  have row := (space h).mp hm
  have fh := viaTrans C ord fil ((space g).mp (t.1.output_mem_of_pairMember gj)) row fg gh
  exact viaIrrefl C fil proper row
    (viaTrans C ord fil ((space f).mp (s.1.output_mem_of_pairMember fi)) row hf fh)

theoremₛ unique (ord : M.IsOrdinal μ) (space : Space I μ X a F)
    (fil : IsFilter_d X U) (proper : Proper_d U)
    (rθ : M.IsCofinality I θ θ) (rτ : M.IsCofinality I τ τ)
    (s : ViaScale I U F θ) (t : ViaScale I U F τ) : θ = τ := by
  obtain_dep ⟨S, hs⟩ := s
  obtain_dep ⟨T, ht⟩ := t
  rcases KP.ordinal_trichotomy_l K rθ.1.1 rτ.1.1 with e | lt | gt
  · exact e
  · exact (notShorter C ord space fil proper hs ht rτ lt).elim
  exact (notShorter C ord space fil proper ht hs rθ gt).elim

end InfinitaryCombinatorics.DoddJensen.Products
