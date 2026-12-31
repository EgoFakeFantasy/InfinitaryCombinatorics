import RandomSent
import RandomSingle
import RandomList

/-! Selecting maps on all old tables and all lists, including new lists over the old alphabet. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomIteration
open RandomCode RandomTree CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs

local_alias "mark" => Bounding.Mark_d M
local_alias "tagged" => RandomTree.Tag_d M
variable {Ω : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B Ω
variable {π : M.Domain}

section
variable (M : Structure.{u})

set_predicate Sent_d / sent_m (D P π H K) in M :=
  ⟪K ∈ P ∧ Retains_d(D,π,H,K)⟫

set_predicate Label_d / label_m (π h X i z) in M :=
  ⟪∃ p H l v K, At_d(X,i,p,H,l) ∧ entry_sat_l(p,v,π) ∧ entry_sat_l(H,K,h) ∧
    RandomTree.tag_sat_l(z,v,K,l)⟫
end

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Mirror_d / mirror_m (w W π h X Y) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(Y,w,W) ∧ ∀ i z, entry_sat_l(i,z,Y) → Label_d(π,h,X,i,z)⟫

set_predicate Mirrors_d / mirrors_m (w O W π h f) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(f) ∧ ∀ X, Formula.satisfies_isFunctionFromTo_iff(X,w,O) →
    (∃ Y, Mirror_d(w,W,π,h,X,Y)) → ∃ Y, entry_sat_l(X,Y,f) ∧ Mirror_d(w,W,π,h,X,Y)⟫

set_predicate Tools_d / tools_m (w D Q E J π A T z) in M using I :=
  ⟪∃ P V W U O C h f, RandomTree.tag_sat_l(z,C,h,f) ∧ RandomCode.stock_sat_l(w,A,T,P) ∧
    Formula.satisfies_isCartesianProduct_iff(V,A,P) ∧ Formula.satisfies_isCartesianProduct_iff(W,V,w) ∧
    Formula.satisfies_isCartesianProduct_iff(U,D,Q) ∧ Formula.satisfies_isCartesianProduct_iff(O,U,w) ∧
    RandomTree.base_sat_l(w,A,T,P,E,J,W,C) ∧ Formula.satisfies_isFunction_iff(h) ∧
    (∀ H ∈ Q, ∃ K, entry_sat_l(H,K,h) ∧ Sent_d(D,P,π,H,K)) ∧ Mirrors_d(w,O,W,π,h,f)⟫
end

theoremₛ mirror (total : ∀ i, M.mem i w → ∃ z, M.mem z W ∧ Label_d M π h X i z) :
    ∃ Y, Mirror_d pairs w W π h X Y := by
  let ρ := (((Definable.nilEnv w).push π).push h).push X
  let φ : BinarySchema 3 := {
    code := closedₛ label_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i z : φ.denote ρ i z ↔ Label_d M π h X i z :=
    readₛ label_sat_l M Z.1 ((ρ.push i).push z)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨Y,fn,sel⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := W) (by
    intro i hi
    obtain_dep ⟨z,hz,lab⟩ := total i hi
    exact ⟨z,hz,(rel i z).mpr lab⟩)
  exact ⟨Y,fn,fun i z iz => (rel i z).mp (sel i z iz)⟩

theoremₛ mirrors (w O W π h : M.Domain) :
    ∃ f, Mirrors_d pairs w O W π h f := by
  obtainₛ A,space := ⟪w ⟶ O⟫ using pairs
  let ρ := ((((Definable.nilEnv w).push w).push W).push π).push h
  let φ : BinarySchema 4 := {
    code := closedₛ mirror_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel X Y : φ.denote ρ X Y ↔ Mirror_d pairs w W π h X Y :=
    readₛ mirror_sat_l pairs Z.1 ((ρ.push X).push Y)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f,fn,pick⟩ := select_partial Z φ ρ _ rel A
  exact ⟨f,fn,fun X hx ready => pick X ((space X).mpr hx) ready⟩

/-- Prepare the factor's club parameter, the transfer of all tables
and the transfer of all possible lists before taking the lifted hull.
The stock in the factor includes new tables as well. -/
theoremₛ tools (step : Single_d pairs w A T) (alpha : Alphabet_d pairs w E)
    (part : Partition_d pairs w J)
    (send : ∀ H, M.mem H Q → ∃ K, Decisions_d M w A T K ∧ Retains_d M D π H K) :
    ∃ z, Tools_d pairs w D Q E J π A T z := by
  obtain_dep ⟨P,bank⟩ := stock Z w A T
  obtainₛ V,pr := ⟪A × P⟫ using pairs
  obtainₛ W,rect := ⟪V × w⟫ using pairs
  obtainₛ U,pd := ⟪D × Q⟫ using pairs
  obtainₛ O,box := ⟪U × w⟫ using pairs
  obtain_dep ⟨C,club⟩ := step P E J V W bank alpha part pr rect
  let ρ := (((Definable.nilEnv w).push D).push P).push π
  let φ : BinarySchema 3 := {
    code := closedₛ sent_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel H K : φ.denote ρ H K ↔ Sent_d M D P π H K :=
    readₛ sent_sat_l M Z.1 ((ρ.push H).push K)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨h,fn,transfer⟩ := select_class Z φ ρ _ rel Q (by
    intro H hq
    obtain_dep ⟨K,dec,ok⟩ := send H hq
    exact ⟨K,(bank K).mpr dec,ok⟩)
  obtain_dep ⟨f,lookup⟩ := mirrors Z w O W π h
  obtain_dep ⟨z,key⟩ := RandomTree.tag Z C h f
  exact ⟨z,P,V,W,U,O,C,h,f,key,bank,pr,rect,pd,box,club,fn,transfer,lookup⟩

end RandomIteration
end InfinitaryCombinatorics.CountableSupport
