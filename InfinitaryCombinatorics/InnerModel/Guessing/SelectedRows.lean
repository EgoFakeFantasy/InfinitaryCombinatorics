import InfinitaryCombinatorics.InnerModel.Guessing.Enumeration
import InfinitaryCombinatorics.InnerModel.Lists.Late

/-! # Rows of selected traces for W

A row at δ contains the selected points of each available trace B for
each potential full order type τ up to a fixed ordinal. The pair (B,τ) determines the
entry. Entries are filtered for countability only at enumeration time.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Ideal
section
variable (I : kpair_convention_l.Interpretation M)

set_predicate ChosenPart / chosenPart_m (ν L B τ T) in M using I :=
  ⟪∀ b, b ∈ T ↔ b ∈ B ∧ Selected(ν,L,B,τ,b)⟫

set_predicate PartKey / partKey_m (ν L P J T p) in M using I :=
  ⟪∃ B ∈ P, ∃ τ ∈ J, kpair_sat_l(p,B,τ) ∧ ChosenPart(ν,L,B,τ,T)⟫

set_predicate PartRow / partRow_m (χ ν L A δ D) in M using I :=
  ⟪Formula.satisfies_cardinalLessOrEqual_iff(D,χ) ∧
    (Formula.satisfies_isLimitOrdinal_iff(δ) →
      ∃ P, Formula.satisfies_orderedPairMem_iff(δ,P,A) ∧
        ∀ B ∈ P, ∀ τ, Endpoint(τ,χ) → ∀ T, T ⊆ δ → ChosenPart(ν,L,B,τ,T) → T ∈ D)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ μ ν L A : M.Domain}

/-- The ordinal indexing the types need not be an initial ordinal. -/
theoremₛ part_rows_at {κ : M.Domain} (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w κ)
    (upper : M.CardinalLessOrEqual I χ κ) (lower : M.CardinalLessOrEqual I κ χ)
    (rows : ∀ δ, M.mem δ μ → M.IsLimitOrdinal δ →
      ∃ P, M.PairMember I δ P A ∧ M.CardinalLessOrEqual I P χ) (ν L : M.Domain) :
    ∃ R F, M.IsSetFunctionFromTo I F μ R ∧
      ∀ δ D, M.PairMember I δ D F → PartRow I χ ν L A δ D := by
  let φ : BinarySchema 4 := ⟨closedₛ partRow_m
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let env := (⟨fun _ => χ,fun _ => χ⟩ : Env M 1).push ν |>.push L |>.push A
  have read δ D : φ.denote env δ D ↔ PartRow I χ ν L A δ D := readₛ partRow_sat_l I Z.1 ..
  apply choose_graph C φ env read
  intro δ dm
  by_cases lim : M.IsLimitOrdinal δ
  · obtain_dep ⟨P,dp,pc⟩ := rows δ dm lim
    obtain_dep ⟨J,seg⟩ := closed_segment C χ
    have jc := ZF.infinite_insert_l I Z hw inf upper seg
    obtainₛ K, product := ⟪P × J⟫ using I via Z
    obtainₛ Q, pow := ⟪𝒫(δ)⟫ via Z
    obtainₛ D, cut := ⟪T ∈ Q | ∃ p, PartKey(ν,L,P,J,T,p)⟫ via Z using I
    refine ⟨D,?_,fun _ => ⟨P,dp,?_⟩⟩
    · let ψ : BinarySchema 4 := ⟨closedₛ partKey_m
        (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
      let ρ := (⟨fun _ => ν,fun _ => ν⟩ : Env M 1).push L |>.push P |>.push J
      have val T p : ψ.denote ρ T p ↔ PartKey I ν L P J T p := readₛ partKey_sat_l I Z.1 ..
      refine transLE C (transLE C (code_bound C ψ ρ val (fun T m => ((cut T).mp m).2) ?_ ?_)
        (ZF.infinite_product_l I Z hw inf (transLE C pc upper) jc product)) lower
      · rintro T p ⟨B,bp,τ,tj,code,_⟩
        exact (product p).mpr ⟨B,bp,τ,tj,code⟩
      rintro T U p ⟨B,_,τ,_,x,h⟩ ⟨B',_,τ',_,y,g⟩
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M x y
      exact Z.1.eq_of_same_members T U (fun b => (h b).trans (g b).symm)
    intro B bp τ tc T td chosen
    obtain_dep ⟨p,code⟩ := I.total B τ
    exact (cut T).mpr ⟨(pow T).mpr td,p,B,bp,τ,(seg τ).mpr tc,code,chosen⟩
  obtainₛ D, empty := ⟪∅[M]⟫
  exact ⟨D,subset_le C (fun x m => (empty x m).elim),fun h => (lim h).elim⟩

theoremₛ part_rows (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w χ)
    (rows : ∀ δ, M.mem δ μ → M.IsLimitOrdinal δ →
      ∃ P, M.PairMember I δ P A ∧ M.CardinalLessOrEqual I P χ) (ν L : M.Domain) :
    ∃ R F, M.IsSetFunctionFromTo I F μ R ∧
      ∀ δ D, M.PairMember I δ D F → PartRow I χ ν L A δ D :=
  part_rows_at C hw inf (subset_le C (fun _ h => h)) (subset_le C (fun _ h => h)) rows ν L

end InfinitaryCombinatorics.DoddJensen.Guessing
