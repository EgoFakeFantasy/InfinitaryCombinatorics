import InfinitaryCombinatorics.InnerModel.Tables.Rows
import InfinitaryCombinatorics.InnerModel.StarAvoid

/-! # Widths for a table on one enumerated support -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Position / position_m (p x k) in M using I :=
  ⟪Formula.satisfies_orderedPairMem_iff(k,x,p)⟫

set_predicate Sufficient / sufficient_m (T p n v) in M using I :=
  ⟪∀ A, Formula.satisfies_orderedPairMem_iff(n,A,T) →
    ∀ x ∈ A, ∃ k ∈ v, Formula.satisfies_orderedPairMem_iff(k,x,p)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w N κ D T p Y n : M.Domain}

theoremₛ width_exists (hw : M.IsOmega w) (row : Row I w D T) (support : Total I T Y)
    (list : SupportList I w κ Y p) (nw : M.mem n w) :
    ∃ v, M.mem v w ∧ Sufficient I T p n v := by
  obtain_dep ⟨A, _, na⟩ := row.1.2.2 n nw
  let φ : BinarySchema 1 := ⟨closedₛ position_m (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => p, fun _ => p⟩
  have read x k : φ.denote ρ x k ↔ Position I p x k := readₛ position_sat_l I ..
  obtain_dep ⟨g, gn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := A) (Y := w) (by
    intro x xa
    obtain_dep ⟨k, kw, kx⟩ := list.2 x ((support x).mpr ⟨n, A, na, xa⟩)
    exact ⟨k, kw, (read x k).mpr kx⟩)
  obtainₛ L, ran := ⟪ranₛ(g)⟫ via Z, gn
  obtain_dep ⟨b, bw, size⟩ := row.2 n A na
  have fin : Finite_d I w L := ⟨b, bw, ZF.range_size_l I Z ((hw.isOrdinal K).mem bw) size gn ran⟩
  obtain_dep ⟨v, vw, high⟩ := ZF.finite_nat_bound_l I Z hw fin fun k m =>
    ((ran k).mp m).elim fun _ e => gn.output_mem_of_pairMember e
  refine ⟨v, vw, ?_⟩
  intro B nb x xb
  obtain rfl := row.1.1.2 n A B na nb
  obtain_dep ⟨k, _, xk⟩ := gn.2.2 x xb
  exact ⟨k, high k ((ran k).mpr ⟨x, xk⟩), (read x k).mp (pick x k xk)⟩

theoremₛ width_function (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (row : Row I w D T) (support : Total I T Y) (list : SupportList I w κ Y p) :
    ∃ f, M.mem f N ∧ ∀ n v, M.PairMember I n v f → Sufficient I T p n v := by
  let φ : BinarySchema 2 := ⟨closedₛ sufficient_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases T (fun _ => p), fun _ => T⟩
  have read i v : φ.denote ρ i v ↔ Sufficient I T p i v := readₛ sufficient_sat_l I ..
  obtain_dep ⟨f, fn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := w) (Y := w) (by
    intro i iw
    obtain_dep ⟨v, vw, enough⟩ := width_exists C hw row support list iw
    exact ⟨v, vw, (read i v).mpr enough⟩)
  exact ⟨f, (sp f).mpr fn, fun i v iv => (read i v).mp (pick i v iv)⟩

end InfinitaryCombinatorics.DoddJensen.Tables
