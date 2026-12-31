import RandomTests
import RandomHull

/-! Comparing avoidance of actual null sets and of tests over a hull. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomCode
open CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (I : kpair_convention_l.Interpretation M)

/-- Every test belonging to N misses the point eventually on some
colour. No uniform choice of the colour across tests is required. -/
set_predicate Passes_d / passes_m (w E J N x) in M using I :=
  ⟪x ⊆ w ∧ ∀ f ∈ N, Formula.satisfies_isFunctionFromTo_iff(f,w,w) →
    ¬ recurs_sat_l(w,E,J,f,x)⟫

set_predicate Encodes_d / encodes_m (w E J X f) in M using I :=
  ⟪∀ x ∈ X, recurs_sat_l(w,E,J,f,x)⟫

set_predicate Fails_d / fails_m (w P E J f X) in M using I :=
  ⟪∀ x, x ∈ X ↔ x ∈ P ∧ recurs_sat_l(w,E,J,f,x)⟫

end

theoremₛ reflect_nulls (hw : M.IsOmega w) (py : pow P w) (alpha : Alphabet_d pairs w E)
    (part : Partition_d pairs w J) : OnHulls pairs w (fun N =>
      ∀ x, Passes_d pairs w E J N x → Random_d pairs w P N x) := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ A,cut := ⟪X ∈ Q | null_sat_l(w,P,X)⟫ using pairs
  obtainₛ W,space := ⟪w ⟶ w⟫ using pairs
  let ρ := (((Definable.nilEnv w).push w).push E).push J
  let φ : BinarySchema 3 := {
    code := closedₛ encodes_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X f : φ.denote ρ X f ↔ Encodes_d pairs w E J X f :=
    readₛ encodes_sat_l pairs Z.1 ((ρ.push X).push f)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,fn,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := W) (by
    intro X h
    obtain_dep ⟨f,ff,all⟩ := code_null Z hw py alpha part ((cut X).mp h).2
    exact ⟨f,(space f).mpr ff,(rel X f).mpr all⟩)
  refine ⟨F,?_⟩
  intro χ I N hull _ hn x pass
  refine ⟨(py x).mpr pass.1,?_⟩
  intro X xn small hx
  obtain_dep ⟨f,hf,xf⟩ := fn.2.2 X ((cut X).mpr ⟨(pq X).mpr small.1,small⟩)
  exact pass.2 f (hull_lookup Z hull fn.1 hn xn xf) ((space f).mp hf)
    ((rel X f).mp (pick X f xf) x hx)

theoremₛ reflect_tests (hw : M.IsOmega w) (py : pow P w) (alpha : Alphabet_d pairs w E)
    (J : M.Domain) : OnHulls pairs w (fun N =>
      ∀ x, Random_d pairs w P N x → Passes_d pairs w E J N x) := by
  obtainₛ W,space := ⟪w ⟶ w⟫ using pairs
  let ρ := ((((Definable.nilEnv w).push w).push P).push E).push J
  let φ : BinarySchema 4 := {
    code := closedₛ fails_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel f X : φ.denote ρ f X ↔ Fails_d pairs w P E J f X :=
    readₛ fails_sat_l pairs Z.1 ((ρ.push f).push X)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,sel⟩ := select_class Z φ ρ _ rel W (by
    intro f _
    obtainₛ X,cut := ⟪x ∈ P | recurs_sat_l(w,E,J,f,x)⟫ using pairs
    exact ⟨X,cut⟩)
  refine ⟨F,?_⟩
  intro χ I N hull _ hn x rand
  refine ⟨(py x).mp rand.1,?_⟩
  intro f nf fn bad
  obtain_dep ⟨X,nx,cut⟩ := sel.lookup Z hull hn nf ((space f).mpr fn)
  have small := null_of_code Z hw py alpha (X := X) (J := J)
    (fun y h => ((cut y).mp h).1) fn (fun y h => ((cut y).mp h).2)
  exact rand.2 X nx small ((cut x).mpr ⟨rand.1,bad⟩)

theoremₛ random_iff (hw : M.IsOmega w) (py : pow P w) (alpha : Alphabet_d pairs w E)
    (part : Partition_d pairs w J) : OnHulls pairs w (fun N =>
      ∀ x, Random_d pairs w P N x ↔ Passes_d pairs w E J N x) := by
  obtain_dep ⟨F,ctrl⟩ := OnHulls.both Z (reflect_tests Z hw py alpha J)
    (reflect_nulls Z hw py alpha part)
  refine ⟨F,?_⟩
  intro χ I N hull wn fn x
  obtain ⟨a,b⟩ := ctrl χ I N hull wn fn
  exact ⟨a x,b x⟩

end RandomCode
end InfinitaryCombinatorics.CountableSupport
