import SmallBasis

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

variable {ω δ γ F K D V b κ : M.Domain}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate PrefixBasis_d / prefixBasis_m (F K κ i E) in M using I :=
  ⟪∃ B R, entry_sat_l(i, B, F) ∧ entry_sat_l(i, R, K) ∧ basis_sat_l(B, R, κ, E)⟫

def CoversRows (M : Structure.{u}) (γ F K E : M.Domain) : Prop :=
  ∀ i B R, M.mem i γ → Entry_d M i B F → Entry_d M i R K →
    ∀ x, M.mem x B → ∃ d, M.mem d E ∧ M.mem d B ∧ Entry_d M d x R

/-- Choose dense sets simultaneously in the ground model, then take
their union. No closure of E under restriction is needed. -/
theorem basis_union (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal pairs ω κ)
    (size : M.CardinalLessOrEqual pairs γ κ) (sys : Row_system_d pairs δ F K b)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (den : PrefixDensity pairs γ F K κ) :
    ∃ E, M.MemberSubset E D ∧ M.CardinalLessOrEqual pairs E κ ∧ CoversRows M γ F K E := by
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
  obtain_dep ⟨Q, all⟩ := ZF.exists_powerSet zf D
  let η := (((Definable.nilEnv F).push F).push K).push κ
  let φ : BinarySchema 3 := {
    code := closedₛ prefixBasis_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i A : φ.denote η i A ↔ PrefixBasis_d pairs F K κ i A :=
    readₛ prefixBasis_sat_l pairs Z.1 ((η.push i).push A)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨G, fn, law⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := γ) (Y := Q) (by
    intro i hi
    obtain_dep ⟨B, R, hb, hr⟩ := prefix_rows Z sys hd hi
    obtain_dep ⟨A, ad⟩ := den i B R hi hb hr
    have link := sys.links i γ B R D V hb hr hd hv (ord.transitive.memberSubset hi)
    exact ⟨A, (all A).mpr (fun x hx => link.mem x (ad.1 x hx)), (read i A).mpr ⟨B, R, hb, hr, ad⟩⟩)
  obtain_dep ⟨H, ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  obtain_dep ⟨E, un⟩ := KP.exists_union kp H
  refine ⟨E, fun x hx => ?_, ZFC.infinite_union_l pairs Z hw inf
    (small_range Z inf.1.1 size fn.1 fn.2.1 ran) un ?_, ?_⟩
  · obtain_dep ⟨A, ha, xa⟩ := (un x).mp hx
    obtain_dep ⟨i, ia⟩ := (ran A).mp ha
    exact (all A).mp (fn.output_mem_of_pairMember ia) x xa
  · intro A ha
    obtain_dep ⟨i, ia⟩ := (ran A).mp ha
    obtain_dep ⟨_, _, _, _, _, small, _⟩ := (read i A).mp (law i A ia)
    exact small
  intro i B R hi hb hr x hx
  obtain_dep ⟨A, _, ia⟩ := fn.2.2 i hi
  obtain_dep ⟨P, S, hp, hs, _, _, dense⟩ := (read i A).mp (law i A ia)
  have ep := sys.conditions.2.1.2 i P B hp hb
  have es := sys.relations.2.1.2 i S R hs hr
  subst P S
  obtain_dep ⟨d, dx, da⟩ := dense x hx
  exact ⟨d, (un d).mpr ⟨A, (ran A).mpr ⟨i, ia⟩, da⟩, dx.1, dx.2.2⟩

theorem bounded_basis (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal pairs ω κ)
    (size : M.CardinalLessOrEqual pairs γ κ) (sys : Row_system_d pairs δ F K b)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (den : PrefixDensity pairs γ F K κ)
    (supp : Row_system_supp_d pairs true ω F)
    (bounded : ∀ X, M.MemberSubset X γ → M.CardinalLessOrEqual pairs X ω →
      ∃ α, M.mem α γ ∧ M.MemberSubset X α) : HasBasis_d pairs D V κ := by
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
  obtain_dep ⟨E, ed, small, cover⟩ := basis_union Z hw inf size sys hd hv den
  refine ⟨E, ed, small, fun p hp => ?_⟩
  obtain_dep ⟨i, B, hi, hb, pb⟩ := row_early Z sys supp ord hd hv bounded hp
  obtain_dep ⟨R, hr⟩ := (sys.relations.2.2 i).mp ((sys.conditions.2.2 i).mpr ⟨B, hb⟩)
  obtain_dep ⟨d, de, db, dp⟩ := cover i B R hi hb hr p pb
  have link := sys.links i γ B R D V hb hr hd hv (ord.transitive.memberSubset hi)
  exact ⟨d, ⟨ed d de, fun eq => KP.mem_irrefl_d kp D (eq ▸ ed d de), (link.order d p db pb).mpr dp⟩, de⟩

end InfinitaryCombinatorics.CountableSupport
