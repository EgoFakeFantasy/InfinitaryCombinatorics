import CategoryBaire
import CategoryFamily

/-! Covering and uniformity for the full meager ideal, with witnesses and lower bounds. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

section
variable (M : Structure.{u})

set_predicate Member_d / member_m (w S N X) in M :=
  ⟪X ⊆ N ∧ Meager_d(w,S,X)⟫

set_predicate Cover_d / cover_m (w S N A) in M :=
  ⟪(∀ X ∈ A, Member_d(w,S,N,X)) ∧ ∀ f ∈ N, ∃ X ∈ A, f ∈ X⟫

set_predicate Positive_d / positive_m (w S N X) in M :=
  ⟪X ⊆ N ∧ ¬ Meager_d(w,S,X)⟫

private set_predicate Unit_d / unit_m (x X) in M :=
  ⟪∀ y, y ∈ X ↔ Formula.satisfies_extensionalEq_iff_eq(y,x)⟫
end

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Space_d / space_m (w S N) in M using I :=
  ⟪fseq_space_sat_l(w,w,S) ∧
    ∀ f, f ∈ N ↔ Formula.satisfies_isFunctionFromTo_iff(f,w,w)⟫

set_predicate Cov_d / cov_m (w S N c) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(c) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,c) ∧ cover_sat_l(w,S,N,A)) ∧
    ∀ k ∈ c, ∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) → ¬ cover_sat_l(w,S,N,A)⟫

set_predicate Non_d / non_m (w S N c) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(c) ∧
    (∃ A, Formula.satisfies_cardinalLessOrEqual_iff(A,c) ∧ positive_sat_l(w,S,N,A)) ∧
    ∀ k ∈ c, ∀ A, Formula.satisfies_cardinalLessOrEqual_iff(A,k) → ¬ positive_sat_l(w,S,N,A)⟫

end

theoremₛ universe_exists (hw : M.IsOmega w) : ∃ S N, Space_d pairs w S N := by
  obtain_dep ⟨S,words⟩ := ZF.fseq_space_exists_l pairs zf hw w
  obtain_dep ⟨N,fns⟩ := ZF.exists_functionSpace zf pairs w w
  exact ⟨S,N,words,fns⟩

theoremₛ size_bound (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (card : M.IsCardinalOf pairs c P) (space : Space_d pairs w S N) :
    M.CardinalLessOrEqual pairs N c := by
  obtain_dep ⟨a,ha⟩ := function_space_bound Z hw py space.2
  obtain_dep ⟨b,hb⟩ := card.2.symm zf pairs
  exact ZF.exists_compositionInjection zf pairs ha hb.1

theoremₛ singletons (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (ord : M.IsOrdinal c) (size : M.CardinalLessOrEqual pairs N c) :
    ∃ A, M.CardinalLessOrEqual pairs A c ∧ Cover_d M w S N A := by
  obtainₛ P,power := ⟪𝒫(N)⟫
  let ρ := Definable.nilEnv w
  let φ : BinarySchema 0 := { code := closedₛ unit_m (.bound 1) .newest }
  have rel x X : φ.denote ρ x X ↔ Unit_d M x X :=
    readₛ unit_sat_l M Z.1 ((ρ.push x).push X) (.bound 1) .newest
  obtain_dep ⟨F,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := N) (Y := P) (by
    intro x hx
    obtain_dep ⟨X,one⟩ := KP.exists_singleton kp x
    exact ⟨X,(power X).mpr (fun y hy => ((one y).mp hy).symm ▸ hx),(rel x X).mpr one⟩)
  obtainₛ A,ran := ⟪ranₛ(F)⟫
  refine ⟨A,small_range Z ord size fn.1 fn.2.1 ran,?_,?_⟩
  · intro X hx
    obtain_dep ⟨x,xx⟩ := (ran X).mp hx
    exact ⟨(power X).mp (fn.output_mem_of_pairMember xx),
      one_meager Z hw space.1 ((space.2 x).mp (fn.input_mem_of_pairMember xx))
        ((rel x X).mp (law x X xx))⟩
  intro f hf
  obtain_dep ⟨X,fx⟩ := (fn.2.1 f).mp hf
  exact ⟨X,(ran X).mpr ⟨f,fx⟩,(((rel f X).mp (law f X fx)) f).mpr rfl⟩

theoremₛ non_of_avoid (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (card : M.IsCardinal pairs c) (size : M.CardinalLessOrEqual pairs N c)
    (avoid : ∀ k, M.mem k c → ∀ X, M.CardinalLessOrEqual pairs X k →
      (∀ f, M.mem f X → M.IsSetFunctionFromTo pairs f w w) → EventuallyDifferent.Avoids_d pairs w X) :
    Non_d pairs w S N c := by
  refine ⟨card,⟨N,size,fun _ h => h,proper Z hw space.1 space.2⟩,?_⟩
  intro k hk X small test
  exact test.2 (avoided Z hw space.1 (avoid k hk X small (fun f hf => (space.2 f).mp (test.1 f hf))))

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
