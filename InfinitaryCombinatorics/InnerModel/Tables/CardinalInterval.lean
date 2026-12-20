import InfinitaryCombinatorics.InnerModel.Tables.DominatingCofinality
import InfinitaryCombinatorics.InnerModel.Products.RegularFactors
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Card.Cofinality.OrderType

/-! # The interval of cardinals from 𝔡 up to the continuum

Use [d,c) so that the definition includes c = d. Finiteness is the
model's own finiteness, including in nonstandard models.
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

set_predicate Interval / interval_m (d c B) in M using I :=
  ⟪∀ r, r ∈ B ↔ r ∈ c ∧ Formula.satisfies_isCardinal_iff(r) ∧ d ⊆ r⟫

set_predicate Gap / gap_m (w d c) in M using I :=
  ⟪∃ B, Interval(d,c,B) ∧ Finite_d(w,B)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w N d c B κ δ : M.Domain}

theoremₛ interval_exists (d c : M.Domain) : ∃ B, Interval I d c B := by
  obtainₛ B, sep := ⟪r ∈ c | Formula.satisfies_isCardinal_iff(r) ∧ d ⊆ r⟫ via Z using I
  exact ⟨B, sep⟩

theoremₛ no_singular_in_gap (hw : M.IsOmega w) (cd : M.IsCardinal I d)
    (ck : M.IsCardinal I κ) (dk : M.mem d κ) (kc : M.MemberSubset κ c)
    (cf : M.IsCofinality I δ κ) (lt : M.mem δ κ) (gap : Gap I w d c) : False := by
  obtain_dep ⟨B, intv, fin⟩ := gap
  obtainₛ T, sep := ⟪r ∈ B | r ∈ κ⟫ via Z
  have tf := ZF.finite_subset_l I Z fin (Y := T) (fun r m => ((sep r).mp m).1)
  have td := (sep d).mpr ⟨(intv d).mpr ⟨kc d dk, cd, fun _ m => m⟩, dk⟩
  obtain_dep ⟨m, mt, high⟩ := ZF.finite_max_l I Z hw ck.1 tf
    (fun i h => ((sep i).mp h).2) ⟨d, td⟩
  obtain_dep ⟨mb, mk⟩ := (sep m).mp mt
  obtain_dep ⟨r, rk, inf, _, _, mr⟩ := Products.aboveRegular C hw ck cf lt mk
  have sub := ((intv m).mp mb).2.2
  have rt := (sep r).mpr ⟨(intv r).mpr ⟨kc r rk, inf.1, fun x h =>
    inf.1.1.transitive m mr x (sub x h)⟩, rk⟩
  rcases high r rt with rm | eq
  · exact KP.mem_irrefl_d K r (inf.1.1.transitive m mr r rm)
  subst r
  exact KP.mem_irrefl_d K m mr

theoremₛ high_of_gap (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (cd : M.IsCardinal I d) (hd : Ev_d_d I w N d)
    (ck : M.IsCardinal I κ) (dk : M.MemberSubset d κ) (kc : M.MemberSubset κ c)
    (cf : M.IsCofinality I δ κ) (gap : Gap I w d c) : M.mem w δ := by
  rcases KP.ordinal_trichotomy_l K cd.1 ck.1 with eq | lt | kd
  · subst κ
    exact d_cof_uncountable C hw sp hd cf
  · rcases KP.ordinal_trichotomy_l K (hw.isOrdinal K) cf.1.1 with eq | wd | dw
    · subst δ
      have wk := dk w (ev_d_gt_omega_l I Z hw sp cd hd)
      exact (no_singular_in_gap C hw cd ck lt kc cf wk gap).elim
    · exact wd
    have wk := dk w (ev_d_gt_omega_l I Z hw sp cd hd)
    exact (no_singular_in_gap C hw cd ck lt kc cf (ck.1.transitive w wk δ dw) gap).elim
  exact (KP.mem_irrefl_d K κ (dk κ kd)).elim

end InfinitaryCombinatorics.DoddJensen.Tables
