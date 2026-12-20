import InfinitaryCombinatorics.InnerModel.Tables.SupportLower

/-! # A cofinal family of tables dominates Baire space -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Tables
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Height / height_m (w S n h) in M using I :=
  ⟪∀ A, Formula.satisfies_orderedPairMem_iff(n,A,S) → ∀ x ∈ A, x ∈ w → x ∈ h⟫

set_predicate Heights / heights_m (w N S g) in M using I :=
  ⟪g ∈ N ∧ ∀ n h, Formula.satisfies_orderedPairMem_iff(n,h,g) → Height(w,S,n,h)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w N D κ S t : M.Domain}

theoremₛ height_exists (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (row : Row I w D S) : ∃ g, Heights I w N S g := by
  let φ : BinarySchema 2 := ⟨closedₛ height_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases w (fun _ => S), fun _ => w⟩
  have read n h : φ.denote ρ n h ↔ Height I w S n h := readₛ height_sat_l I ..
  obtain_dep ⟨g, fn, pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := w) (Y := w) (by
    intro n nw
    obtain_dep ⟨A, _, na⟩ := row.1.2.2 n nw
    obtainₛ Y, sep := ⟪x ∈ A | x ∈ w⟫ via Z
    have fin := ZF.finite_subset_l I Z (row.2 n A na) (Y := Y) (fun x m => ((sep x).mp m).1)
    obtain_dep ⟨h, hw', high⟩ := ZF.finite_nat_bound_l I Z hw fin (fun x m => ((sep x).mp m).2)
    refine ⟨h, hw', (read n h).mpr ?_⟩
    intro B nb x xb xw
    obtain rfl := row.1.1.2 n A B na nb
    exact high x ((sep x).mpr ⟨xb, xw⟩))
  exact ⟨g, (sp g).mpr fn, fun n h nh => (read n h).mp (pick n h nh)⟩

theoremₛ dominatingOfRows (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (wk : M.MemberSubset w κ) (pow : M.IsPowerSetOf D κ) (ord : M.IsOrdinal t)
    (h : RowBound I w D t) : Ev_dom_size_d I w N t := by
  obtain_dep ⟨F, size, rows, co⟩ := h
  let φ : BinarySchema 2 := ⟨closedₛ heights_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases w (fun _ => N), fun _ => w⟩
  have read S g : φ.denote ρ S g ↔ Heights I w N S g := readₛ heights_sat_l I ..
  obtain_dep ⟨G, small, fromRow, onto⟩ := map_family C ord size φ ρ (by
    intro T tf
    obtain_dep ⟨g, high⟩ := height_exists C hw sp (rows T tf)
    exact ⟨g, (read T g).mpr high⟩)
  refine ⟨G, ⟨?_, ?_⟩, small⟩
  · intro g gg
    obtain_dep ⟨T, _, high⟩ := fromRow g gg
    exact ((read T g).mp high).1
  intro f fn
  have ff := (sp f).mp fn
  obtain_dep ⟨T, row, hits⟩ := singletonRows C hw pow (ff.mono_target_l I wk)
  obtain_dep ⟨R, rf, above⟩ := co T row
  obtain_dep ⟨g, gg, high⟩ := onto R rf
  obtain_dep ⟨z, _, zw⟩ := hw.1.1
  refine ⟨g, gg, z, zw, ?_⟩
  intro n nw _ x y nx ny
  obtain_dep ⟨A, na, xa⟩ := hits n x nx
  obtain_dep ⟨B, _, nb⟩ := (rows R rf).1.2.2 n nw
  exact Or.inl (((read R g).mp high).2 n y ny B nb x
    (above n A B na nb x xa) (ff.output_mem_of_pairMember nx))

end InfinitaryCombinatorics.DoddJensen.Tables
