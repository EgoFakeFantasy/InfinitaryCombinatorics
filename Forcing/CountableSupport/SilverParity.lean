import BinaryReal

/-! The parity of each initial segment of a Silver word. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Silver
open BinaryTree YesMetaZFC.SetTheory.Descriptive
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}
local_alias "poset" => BinaryTree.Order pairs w B S A T true

section
variable (M : Structure.{u})

/-- F contains the even-parity prefix lengths of t. Behavior
beyond the end of the word is immaterial. -/
set_predicate Run_d / run_m (w t F) in M :=
  ⟪(∀ o, Formula.satisfies_isEmpty_iff(o) → o ∈ F) ∧
    ∀ i ∈ w, ∀ j x, Formula.satisfies_isSuccessor_iff(j,i) → entry_sat_l(i,x,t) →
      (j ∈ F ↔ (i ∈ F ↔ Formula.satisfies_isEmpty_iff(x)))⟫

private set_predicate Tick_d / tick_m (t i a b) in M :=
  ⟪Formula.satisfies_isEmpty_iff(b) ↔
    (Formula.satisfies_isEmpty_iff(a) ↔ ∃ x, entry_sat_l(i,x,t) ∧ Formula.satisfies_isEmpty_iff(x))⟫
end

/-- Recursion runs inside the model, including on words whose
length may be externally nonstandard. -/
theoremₛ parity (hw : M.IsOmega w) (seq : M.IsSetFunctionFromTo pairs t k B) :
    ∃ F, Run_d M w t F := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨one,succ,h1⟩ := hw.1.2 o ho
  let ρ := (Definable.nilEnv w).push t
  let φ : UnarySchema (1+2) := {
    code := closedₛ tick_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i a b : φ.denote ((ρ.push i).push a) b ↔ Tick_d M t i a b :=
    readₛ tick_sat_l M Z.1 (((ρ.push i).push a).push b)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,init,step⟩ := ZFC.indexed_choice_l pairs Z φ ρ hw ho (by
    intro i a _ _
    by_cases keep : (∀ x, ¬ M.mem x a) ↔ ∃ x, Entry_d M i x t ∧ ∀ y, ¬ M.mem y x
    · exact ⟨o,ho,(rel i a o).mpr ⟨fun _ => keep,fun _ => empty⟩⟩
    exact ⟨one,h1,(rel i a one).mpr ⟨fun h => (h o succ.predecessor_mem).elim,
      fun h => (keep h).elim⟩⟩)
  obtainₛ F,mem := ⟪i ∈ w | ∃ a, entry_sat_l(i,a,f) ∧ Formula.satisfies_isEmpty_iff(a)⟫
  have read i a (ia : Entry_d M i a f) : M.mem i F ↔ ∀ x, ¬ M.mem x a := by
    refine (mem i).trans ⟨?_,fun h => ⟨fn.input_mem_of_pairMember ia,a,ia,h⟩⟩
    rintro ⟨_,b,ib,hb⟩
    exact fn.1.2 i b a ib ia ▸ hb
  refine ⟨F,fun z hz => (read z o (init z hz)).mpr empty,?_⟩
  intro i hi j x sj ix
  obtain_dep ⟨l,sl,hl⟩ := hw.1.2 i hi
  obtain_dep ⟨a,_,ia⟩ := fn.2.2 i hi
  obtain_dep ⟨b,_,jb⟩ := fn.2.2 j (sl.eq Z.1 sj ▸ hl)
  have law := (rel i a b).mp (step i j a b sj ia jb)
  refine (read j b jb).trans (law.trans (iff_congr (read i a ia).symm ?_))
  constructor
  · rintro ⟨y,iy,hy⟩
    exact seq.1.2 i y x iy ix ▸ hy
  exact fun h => ⟨x,ix,h⟩

end Silver
end InfinitaryCombinatorics.CountableSupport
