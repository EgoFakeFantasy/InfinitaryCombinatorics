import LocalReduction

/-! Localization of arbitrary internally countable families. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WidthCoding
open YesMetaZFC.SetTheory.Combinatorics
variable {w h k A J E L i j f g s B X v R : M.Domain}

variable (M : Structure.{u}) in
private set_predicate Takes_d / takes_m (J h i x) in M :=
  ⟪∃ f j b, entry_sat_l(f,j,J) ∧ entry_sat_l(i,b,h) ∧ j ∈ b ∧ entry_sat_l(i,x,f)⟫

variable (M : Structure.{u}) in
private set_predicate AtRank_d / atRank_m (J i x j) in M :=
  ⟪∃ f, entry_sat_l(f,j,J) ∧ entry_sat_l(i,x,f)⟫

/-- Use an injection of the entire family into ω. A slot only takes
values whose ranks are below its width. Choose one such rank for each
distinct value to bound the slot, allowing repetitions of a value. -/
private theoremₛ rank_bound (idx : M.IsSetInjectionFromTo pairs J A k)
    (family : ∀ f, M.mem f A → M.IsSetFunctionFromTo pairs f w w) (i : M.Domain)
    (read : ∀ x, M.mem x X → ∃ j, M.mem j B ∧ AtRank_d M J i x j) :
    M.CardinalLessOrEqual pairs X B := by
  let ρ := ((Definable.nilEnv w).push J).push i
  let φ : BinarySchema 2 := {
    code := closedₛ atRank_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x j : φ.denote ρ x j ↔ AtRank_d M J i x j :=
    readₛ atRank_sat_l M Z.1 ((ρ.push x).push j)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨T,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := X) (Y := B) (by
    intro x hx
    obtain_dep ⟨j,hj,hit⟩ := read x hx
    exact ⟨j,hj,(rel x j).mpr hit⟩)
  refine ⟨T,fn,?_⟩
  intro x y j xj yj
  obtain_dep ⟨f,fj,ix⟩ := (rel x j).mp (law x j xj)
  obtain_dep ⟨g,gj,iy⟩ := (rel y j).mp (law y j yj)
  have eq := idx.2 f g j fj gj
  subst g
  exact (family f (idx.1.input_mem_of_pairMember fj)).1.2 i x y ix iy

theoremₛ indexed_slots (fh : M.IsSetFunctionFromTo pairs h w w)
    (grow : ∀ j, M.mem j k → ∃ t, M.mem t w ∧ ∀ i, M.mem i w → ¬ M.mem i t →
      ∃ b, M.mem b w ∧ Entry_d M i b h ∧ M.mem j b)
    (size : M.CardinalLessOrEqual pairs A k)
    (family : ∀ f, M.mem f A → M.IsSetFunctionFromTo pairs f w w) :
    ∃ s, M.IsSetRelationOn pairs s w ∧ Bounded pairs w h s ∧
      ∀ f, M.mem f A → Captures M w f s := by
  obtain_dep ⟨J,idx⟩ := size
  let ρ := ((Definable.nilEnv w).push J).push h
  let φ : BinarySchema 2 := {
    code := closedₛ takes_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i x : φ.denote ρ i x ↔ Takes_d M J h i x :=
    readₛ takes_sat_l M Z.1 ((ρ.push i).push x)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨s,graph,edge⟩ := ZF.exists_setRelationOn_of_denote zf pairs φ ρ w
  refine ⟨s,graph,?_,?_⟩
  · intro i hi
    obtain_dep ⟨b,hb,ib⟩ := fh.2.2 i hi
    obtainₛ X, test := ⟪x ∈ w | entry_sat_l(i,x,s)⟫
    refine ⟨b,hb,ib,X,rank_bound Z idx family i ?_,fun x hx ix => (test x).mpr ⟨hx,ix⟩⟩
    intro x hx
    obtain_dep ⟨f,j,d,fj,id,jd,ix⟩ := (rel i x).mp ((edge i x).mp ((test x).mp hx).2).2.2
    exact ⟨j,(fh.1.2 i d b id ib) ▸ jd,f,fj,ix⟩
  intro f hf
  obtain_dep ⟨j,hj,fj⟩ := idx.1.2.2 f hf
  obtain_dep ⟨t,ht,tail⟩ := grow j hj
  refine ⟨t,ht,fun i hi late x hx ix => ?_⟩
  obtain_dep ⟨b,_,ib,jb⟩ := tail i hi late
  exact (edge i x).mpr ⟨hi,hx,(rel i x).mpr ⟨f,j,b,fj,ib,jb,ix⟩⟩

theoremₛ countable_slots (fh : M.IsSetFunctionFromTo pairs h w w)
    (grow : Diverges M w h) (size : M.CardinalLessOrEqual pairs A w)
    (family : ∀ f, M.mem f A → M.IsSetFunctionFromTo pairs f w w) :
    ∃ s, M.IsSetRelationOn pairs s w ∧ Bounded pairs w h s ∧
      ∀ f, M.mem f A → Captures M w f s := by
  exact indexed_slots Z fh grow size family

end WidthCoding

end InfinitaryCombinatorics.CountableSupport
