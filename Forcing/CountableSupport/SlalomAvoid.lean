import SlalomSize
import SlalomSentence

/-! Missing letters and projection onto old finite alphabets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Narrow
variable {w θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

variable (M : Structure.{u}) in
private set_predicate Unused_d / unused_m (a s i x) in M :=
  ⟪(∃ m, entry_sat_l(i,m,a) ∧ x ∈ m) ∧ ¬ entry_sat_l(i,x,s)⟫

/-- Pick a missing letter at every coordinate as long as the width
is strictly smaller than the alphabet. -/
theoremₛ outside (hw : M.IsOmega w) (width : Budget_d pairs w h)
    (fa : M.IsSetFunctionFromTo pairs a w w) (lt : Bounding.Lt_d M h a)
    (fit : Fits_d pairs w a h s) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ Bounding.Lt_d M g a ∧
      ∀ i x, Entry_d M i x g → ¬ Entry_d M i x s := by
  let ρ := ((Definable.nilEnv w).push a).push s
  let φ : BinarySchema 2 := {
    code := closedₛ unused_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i x : φ.denote ρ i x ↔ Unused_d M a s i x :=
    readₛ unused_sat_l M Z.1 ((ρ.push i).push x)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨k,hk,ik⟩ := width.1.1.2.2 i hi
    obtain_dep ⟨m,hm,im⟩ := fa.2.2 i hi
    obtain_dep ⟨t,ft,lists⟩ := fit.2 i k m ik im
    apply Classical.byContradiction
    intro no
    have small : M.CardinalLessOrEqual pairs k k :=
      ZF.exists_inclusionInjection zf pairs (fun _ h => h)
    apply ZF.finite_ordinal_not_le_l pairs zf hw m hm k (lt i k m ik im)
    apply ZF.ordinal_image_bound_l pairs zf ((hw.isOrdinal kp).mem hk) small ft
    intro x hx
    have ix : Entry_d M i x s := Classical.byContradiction fun notin =>
      no ⟨x,(hw.isOrdinal kp).transitive m hm x hx,(rel i x).mpr ⟨⟨m,im,hx⟩,notin⟩⟩
    obtain_dep ⟨j,jx⟩ := lists x ix
    exact ⟨j,ft.input_mem_of_pairMember jx,jx⟩)
  refine ⟨g,fg,?_,fun i x ix => ((rel i x).mp (law i x ix)).2⟩
  intro i x m ix im
  obtain_dep ⟨k,ik,hx⟩ := ((rel i x).mp (law i x ix)).1
  exact fa.1.2 i k m ik im ▸ hx

variable (M : Structure.{u}) in
private set_predicate Project_d / project_m (a f i y) in M :=
  ⟪∃ m, entry_sat_l(i,m,a) ∧ y ∈ m ∧ ∀ x ∈ m, entry_sat_l(i,x,f) →
    Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

/-- Leave in-alphabet letters unchanged, with arbitrary defaults
elsewhere. -/
theoremₛ project (hw : M.IsOmega w) (fa : Positive_d pairs w a)
    (ff : M.IsSetFunctionFromTo pairs f w w) :
    ∃ g, M.IsSetFunctionFromTo pairs g w w ∧ Bounding.Lt_d M g a ∧
      ∀ i x m, Entry_d M i x f → Entry_d M i m a → M.mem x m → Entry_d M i x g := by
  let ρ := ((Definable.nilEnv w).push a).push f
  let φ : BinarySchema 2 := {
    code := closedₛ project_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i y : φ.denote ρ i y ↔ Project_d M a f i y :=
    readₛ project_sat_l M Z.1 ((ρ.push i).push y)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro i hi
    obtain_dep ⟨m,hm,im⟩ := fa.1.2.2 i hi
    obtain_dep ⟨x,hx,ix⟩ := ff.2.2 i hi
    by_cases yes : M.mem x m
    · exact ⟨x,hx,(rel i x).mpr ⟨m,im,yes,fun y _ iy => ff.1.2 i y x iy ix⟩⟩
    obtain_dep ⟨y,hy⟩ := fa.2 i m im
    exact ⟨y,(hw.isOrdinal kp).transitive m hm y hy,(rel i y).mpr ⟨m,im,hy,
      fun z hz iz => (yes (ff.1.2 i z x iz ix ▸ hz)).elim⟩⟩)
  refine ⟨g,fg,?_,?_⟩
  · intro i y m iy im
    obtain_dep ⟨k,ik,hy,_⟩ := (rel i y).mp (law i y iy)
    exact fa.1.1.2 i k m ik im ▸ hy
  intro i x m ix im xm
  obtain_dep ⟨y,_,iy⟩ := fg.2.2 i (ff.input_mem_of_pairMember ix)
  obtain_dep ⟨k,ik,_,same⟩ := (rel i y).mp (law i y iy)
  exact (same x (fa.1.1.2 i m k im ik ▸ xm) ix).symm ▸ iy

end Narrow

end InfinitaryCombinatorics.CountableSupport
