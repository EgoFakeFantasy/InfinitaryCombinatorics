import InfinitaryCombinatorics.InnerModel.Tables.Rows

/-! # The supports of a cofinal family cover all countable subsets -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics

variable (I : kpair_convention_l.Interpretation M) in
set_predicate SingletonRow / singletonRow_m (p n A) in M using I :=
  ⟪∀ x, x ∈ A ↔ Formula.satisfies_orderedPairMem_iff(n,x,p)⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w D κ p Y t : M.Domain}

/-- A singleton table for a list, including repetitions. -/
theoremₛ singletonRows (hw : M.IsOmega w) (pow : M.IsPowerSetOf D κ)
    (pf : M.IsSetFunctionFromTo I p w κ) :
    ∃ T, Row I w D T ∧ ∀ n x, M.PairMember I n x p →
      ∃ A, M.PairMember I n A T ∧ M.mem x A := by
  let φ : BinarySchema 1 := ⟨closedₛ singletonRow_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => p, fun _ => p⟩
  have read n A : φ.denote ρ n A ↔ SingletonRow I p n A := readₛ singletonRow_sat_l I ..
  obtain_dep ⟨T, tf, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := w) (Y := D) (by
    intro n nw
    obtainₛ A, sep := ⟪x ∈ κ | Formula.satisfies_orderedPairMem_iff(n,x,p)⟫ via Z using I
    exact ⟨A, (pow A).mpr (fun x h => ((sep x).mp h).1), (read n A).mpr fun x =>
      (sep x).trans ⟨And.right, fun e => ⟨pf.output_mem_of_pairMember e, e⟩⟩⟩)
  refine ⟨T, ⟨tf, ?_⟩, ?_⟩
  · intro n A na
    obtain_dep ⟨x, _, nx⟩ := pf.2.2 n (tf.input_mem_of_pairMember na)
    have one : M.IsSingletonOf A x := by
      intro y
      rw [(read n A).mp (pick n A na) y]
      exact ⟨fun ny => pf.1.2 n y x ny nx, fun e => e.symm ▸ nx⟩
    obtain_dep ⟨z, _, zw⟩ := hw.1.1
    obtain_dep ⟨o, zo, ow⟩ := hw.1.2 z zw
    exact ⟨o, ow, singletonBound C one zo.predecessor_mem⟩
  intro n x nx
  obtain_dep ⟨A, _, na⟩ := tf.2.2 n (pf.input_mem_of_pairMember nx)
  exact ⟨A, na, ((read n A).mp (pick n A na) x).mpr nx⟩

theoremₛ blocksOfRows (hw : M.IsOmega w) (wk : M.MemberSubset w κ)
    (pow : M.IsPowerSetOf D κ) (ord : M.IsOrdinal t) (h : RowBound I w D t) :
    Blocks I κ w t := by
  obtain_dep ⟨F, size, rows, co⟩ := h
  let φ : BinarySchema 0 := ⟨closedₛ total_m (.bound 1) .newest⟩
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => w⟩
  have read S Y : φ.denote ρ S Y ↔ Total I S Y := readₛ total_sat_l I ..
  obtain_dep ⟨P, small, fromRow, onto⟩ := map_family C ord size φ ρ (by
    intro S sf
    obtain_dep ⟨Y, val, _⟩ := support_exists C hw pow (rows S sf)
    exact ⟨Y, (read S Y).mpr val⟩)
  refine ⟨P, small, ?_, ?_⟩
  · intro Y yp
    obtain_dep ⟨S, sf, val⟩ := fromRow Y yp
    obtain_dep ⟨B, tot, good⟩ := support_exists C hw pow (rows S sf)
    have eq := Z.1.eq_of_same_members Y B fun x => ((read S Y).mp val x).trans (tot x).symm
    exact eq.symm ▸ good
  rintro Y sub ⟨f, inj⟩
  obtain_dep ⟨z, _, zw⟩ := hw.1.1
  obtain_dep ⟨p, pf, back⟩ := ZF.injection_retract_l I Z inj sub (wk z zw)
  obtain_dep ⟨T, row, hits⟩ := singletonRows C hw pow pf
  obtain_dep ⟨S, sf, above⟩ := co T row
  obtain_dep ⟨B, bp, tot⟩ := onto S sf
  refine ⟨B, bp, ?_⟩
  intro x xy
  obtain_dep ⟨n, nw, xn⟩ := inj.1.2.2 x xy
  obtain_dep ⟨A, na, xa⟩ := hits n x (back x n xn)
  obtain_dep ⟨R, _, nr⟩ := (rows S sf).1.2.2 n nw
  exact ((read S B).mp tot x).mpr ⟨n, R, nr, above n A R na nr x xa⟩

end InfinitaryCombinatorics.DoddJensen.Tables
