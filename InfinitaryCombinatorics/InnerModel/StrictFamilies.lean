import InfinitaryCombinatorics.InnerModel.CoreFamily
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoveringSuccessor

/-! # Strict four-parameter covers in the object language

The size of a block is tested in the ambient model. A single family
works simultaneously for all requests of size less than κ. The
witness for a multiplicity bound above one is an actual singleton.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

section
variable (I : kpair_convention_l.Interpretation M)

/-- An injection into some ordinal below the cutoff. -/
set_predicate Smaller / smaller_m (X η) in M using I :=
  ⟪∃ i ∈ η, Formula.satisfies_cardinalLessOrEqual_iff(X,i)⟫

set_predicate StrictFamily / strictFamily_m (κ θ σ P) in M using I :=
  ⟪(∀ Y ∈ P, Y ⊆ κ ∧ Smaller(Y,κ)) ∧
    ∀ X, X ⊆ κ → Smaller(X,θ) →
      ∃ D, D ⊆ P ∧ Smaller(D,σ) ∧ ∀ x ∈ X, ∃ Y ∈ D, x ∈ Y⟫

set_predicate OneBelow / oneBelow_m (σ) in M :=
  ⟪∃ a ∈ σ, ∃ b ∈ a, ¬ ⊥⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w κ θ σ t : M.Domain}

/-- Use just one K-power set, thinned at the singular cutoff. -/
theoremₛ strictCore (hw : M.IsOmega w) (no : ¬ Im_measurable_d Z)
    (sing : M.IsSingularCardinal I κ) (next : M.IsHartogsNumber I t κ) :
    ∃ P, M.CardinalLessOrEqual I P t ∧
      (∀ B, M.mem B P → M.MemberSubset B κ ∧ Smaller I B κ) ∧
      ∀ X, M.MemberSubset X κ → Smaller I X κ → ∃ B, M.mem B P ∧ M.MemberSubset X B := by
  have wk := dj_singular_uncountable_l Z hw sing
  obtain_dep ⟨Q, ⟨_, f⟩, read⟩ := corePower C hw no ⟨sing.1, wk⟩ next
  obtainₛ P, cut := ⟪Y ∈ Q | Smaller(Y,κ)⟫ via Z using I
  have sub : M.MemberSubset P Q := fun B h => ((cut B).mp h).1
  obtainₛ _, inc := ⟪P ↪ Q⟫ using I via sub
  refine ⟨P, ZF.exists_compositionInjection Z I inc f, ?_, ?_⟩
  · intro B m
    obtain ⟨bq, small⟩ := (cut B).mp m
    exact ⟨((read B).mp bq).1, small⟩
  rintro X xk ⟨a, ak, g, xg⟩
  obtain_dep ⟨r, rk, wr, reg, ar⟩ :=
    ZFC.regular_below_l I C hw sing.1 wk sing.not_regular ak
  obtainₛ _, up := ⟪a ↪ r⟫ using I via (reg.isCardinal.1.transitive a ar)
  have cov := dj_cover_l C hw no (μ := r) ⟨reg.isCardinal, wr⟩ sing.1.1 xk
    (ZF.exists_compositionInjection Z I xg up)
  obtain_dep ⟨Y, core, xy, yk, size⟩ :=
    cov.shrink_l Z hw (dj_core_ordinal_l Z _ sing.1.1) xk
  exact ⟨Y, (cut Y).mpr ⟨(read Y).mpr ⟨yk, core⟩, r, rk, size⟩, xy⟩

theoremₛ strictUpper (hw : M.IsOmega w) (no : ¬ Im_measurable_d Z)
    (sing : M.IsSingularCardinal I κ) (next : M.IsHartogsNumber I t κ)
    (tk : M.MemberSubset θ κ) (one : OneBelow σ) :
    ∃ P, M.CardinalLessOrEqual I P t ∧ StrictFamily I κ θ σ P := by
  obtain_dep ⟨P, size, small, cover⟩ := strictCore C hw no sing next
  refine ⟨P, size, small, ?_⟩
  rintro X xk ⟨i, m, le⟩
  obtain_dep ⟨B, bp, xb⟩ := cover X xk ⟨i, tk i m, le⟩
  obtainₛ D, s := ⟪{B}⟫ via Z
  obtain_dep ⟨a, sa, b, ba, _⟩ := one
  obtain_dep ⟨g, fn, _⟩ := ZF.exists_constantFunction Z I (source := D) ba
  refine ⟨D, fun y h => ((s y).mp h).symm ▸ bp, ⟨a, sa, g, fn, ?_⟩,
    fun x m => ⟨B, (s B).mpr rfl, xb x m⟩⟩
  intro x y z xz yz
  exact ((s x).mp (fn.input_mem_of_pairMember xz)).trans
    ((s y).mp (fn.input_mem_of_pairMember yz)).symm

end InfinitaryCombinatorics.DoddJensen
