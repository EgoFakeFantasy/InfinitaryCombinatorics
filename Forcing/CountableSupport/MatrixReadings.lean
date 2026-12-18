import MatrixLetterImage

/-! A family of actual Baire reals read simultaneously from the terminal relation. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Matrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {B' R' C' J' D' V' E' I' F' G' H' K' S' U' X' Y' : M.Domain}
local_alias "fin" => Finite_d pairs
local_alias "prod" => M.IsCartesianProduct pairs
section
variable (M : Structure.{u})

set_predicate ReadDigit_d / readDigit_m (A H i n m) in M :=
  ⟪∃ p, entry_sat_l(i,p,H) ∧ Letter_d(A,p,n,m)⟫

set_predicate ChooseDigit_d / chooseDigit_m (w A H i n m) in M :=
  ⟪m ∈ w ∧ ((∃ v ∈ w, ReadDigit_d(A,H,i,n,v)) → ReadDigit_d(A,H,i,n,m))⟫
end

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Tune_d / tune_m (w A H i g) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(g,w,w) ∧
    ∀ n m, entry_sat_l(n,m,g) → ChooseDigit_d(w,A,H,i,n,m)⟫

/-- Complete the partial reading arbitrarily off its domain.
All matches below use a digit actually decided by a condition. -/
theoremₛ tune (hw : M.IsOmega w) (A H i : M.Domain) : ∃ g, Tune_d pairs w A H i g := by
  let ρ := ((((Definable.nilEnv w).push w).push A).push H).push i
  let φ : BinarySchema 4 := {
    code := closedₛ chooseDigit_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n m : φ.denote ρ n m ↔ ChooseDigit_d M w A H i n m :=
    readₛ chooseDigit_sat_l M Z.1 ((ρ.push n).push m)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨X,g,fn,law⟩ := ZFC.collect_choice_l pairs Z φ ρ w (by
    intro n _
    by_cases ok : ∃ m, M.mem m w ∧ ReadDigit_d M A H i n m
    · obtain_dep ⟨m,hm,read⟩ := ok
      exact ⟨m,(rel n m).mpr ⟨hm,fun _ => read⟩⟩
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    exact ⟨o,(rel n o).mpr ⟨ho,fun h => (ok h).elim⟩⟩)
  have choose n m (nm : ent n m g) := (rel n m).mp (law n m nm)
  refine ⟨g,⟨fn.1,fn.2.1,?_⟩,choose⟩
  intro n hn
  obtain_dep ⟨m,_,nm⟩ := fn.2.2 n hn
  exact ⟨m,(choose n m nm).1,nm⟩

theoremₛ readings (hw : M.IsOmega w) (γ A H : M.Domain) :
    ∃ X f, func f γ X ∧ ∀ i g, ent i g f → Tune_d pairs w A H i g := by
  let ρ := (((Definable.nilEnv w).push w).push A).push H
  let φ : BinarySchema 3 := {
    code := closedₛ tune_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i g : φ.denote ρ i g ↔ Tune_d pairs w A H i g :=
    readₛ tune_sat_l pairs Z.1 ((ρ.push i).push g)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨X,f,fn,law⟩ := ZFC.collect_choice_l pairs Z φ ρ γ (by
    intro i _
    obtain_dep ⟨g,hg⟩ := tune Z hw A H i
    exact ⟨g,(rel i g).mpr hg⟩)
  exact ⟨X,f,fn,fun i g ig => (rel i g).mp (law i g ig)⟩

end Matrix
end InfinitaryCombinatorics.CountableSupport
