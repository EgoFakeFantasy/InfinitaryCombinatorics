import InfinitaryCombinatorics.InnerModel.Tables.WidthUpper

/-! # One table for a list, a dominating real, and a finite padding

Padding repairs all rows missed by eventual domination. No order
modulo finite sets is imposed on the table space.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Padded / padded_m (w p g b n A) in M using I :=
  ⟪Finite_d(w,A) ∧ ∀ v, Formula.satisfies_orderedPairMem_iff(n,v,g) →
    ∀ k x, Formula.satisfies_orderedPairMem_iff(k,x,p) → (k ∈ b ∨ k ∈ v) → x ∈ A⟫

set_predicate TableFor / tableFor_m (w D p g b S) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(S,w,D) ∧
    ∀ n A, Formula.satisfies_orderedPairMem_iff(n,A,S) → Padded(w,p,g,b,n,A)⟫

set_predicate Parameters / parameters_m (r p g b) in M using I :=
  ⟪∃ q, OrderedPairConvention.Interpretation.satisfies_code_iff(q,p,g) ∧
    OrderedPairConvention.Interpretation.satisfies_code_iff(r,q,b)⟫

set_predicate FromTriple / fromTriple_m (w D r S) in M using I :=
  ⟪∀ p g b, Parameters(r,p,g,b) → TableFor(w,D,p,g,b,S)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w D κ p g b S : M.Domain}

theoremₛ tableFor_exists (hw : M.IsOmega w) (pow : M.IsPowerSetOf D κ)
    (pf : M.IsSetFunctionFromTo I p w κ) (gf : M.IsSetFunctionFromTo I g w w)
    (bw : M.mem b w) : ∃ S, TableFor I w D p g b S := by
  let φ : BinarySchema 4 := ⟨closedₛ padded_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨Fin.cases w (Fin.cases p (Fin.cases g (fun _ => b))), fun _ => w⟩
  have read i A : φ.denote ρ i A ↔ Padded I w p g b i A := readₛ padded_sat_l I Z.1 ..
  obtain_dep ⟨T, fn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := w) (Y := D) (by
    intro n nw
    obtain_dep ⟨v, vw, nv⟩ := gf.2.2 n nw
    obtain_dep ⟨u, uw, bu, vu⟩ := commonWidth C hw bw vw
    obtainₛ f, res := ⟪p ↾ u⟫ using I via Z
    have ff := res.isSetFunctionFromTo pf (hw.transitive K u uw)
    obtainₛ A, ran := ⟪ranₛ(f)⟫ via Z, ff
    have ak : M.MemberSubset A κ := fun x m =>
      ((ran x).mp m).elim fun _ e => ff.output_mem_of_pairMember e
    have fin : Finite_d I w A := ⟨u, uw, ZF.range_size_l I Z ((hw.isOrdinal K).mem uw)
      (ZF.exists_inclusionInjection Z I (source := u) (fun _ m => m)) ff ran⟩
    refine ⟨A, (pow A).mpr ak, (read n A).mpr ⟨fin, ?_⟩⟩
    intro t nt k x kx kt
    obtain rfl := gf.1.2 n v t nv nt
    exact (ran x).mpr ⟨k, (res.2 k x).mpr ⟨kt.elim (bu k) (vu k), kx⟩⟩)
  exact ⟨T, fn, fun i A ia => (read i A).mp (pick i A ia)⟩

theoremₛ tableFor_row (h : TableFor I w D p g b S) : Row I w D S :=
  ⟨h.1, fun i A ia => (h.2 i A ia).1⟩

theoremₛ dominatesTable {f T} (hw : M.IsOmega w)
    (ff : M.IsSetFunctionFromTo I f w w) (gf : M.IsSetFunctionFromTo I g w w)
    (width : ∀ n v, M.PairMember I n v f → Sufficient I T p n v)
    (le : Ev_le_d I w f g) :
    ∃ b, M.mem b w ∧ ∀ S, TableFor I w D p g b S → RowLe I T S := by
  obtain_dep ⟨m, mw, high⟩ := le
  obtain_dep ⟨a, aw, cut⟩ := fe_prefix_bound_l I Z hw mw ff
  refine ⟨a, aw, ?_⟩
  intro R row n A B na nb x xa
  have nw := row.1.input_mem_of_pairMember nb
  obtain_dep ⟨v, vw, nv⟩ := ff.2.2 n nw
  obtain_dep ⟨u, uw, nu⟩ := gf.2.2 n nw
  obtain_dep ⟨k, kv, kx⟩ := width n v nv A na x xa
  refine (row.2 n B nb).2 u nu k x kx ?_
  by_cases nm : M.mem n m
  · exact Or.inl (((hw.isOrdinal K).mem aw).transitive v (cut n v nm nv) k kv)
  right
  rcases high n nw nm v u nv nu with vu | eq
  · exact ((hw.isOrdinal K).mem uw).transitive v vu k kv
  exact eq ▸ kv

end InfinitaryCombinatorics.DoddJensen.Tables
