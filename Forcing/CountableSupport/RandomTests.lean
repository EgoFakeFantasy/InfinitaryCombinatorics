import RandomColumns

/-! An interchangeable Baire-space presentation of Cantor null sets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomCode
open CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

/-- A null set has one code whose restriction to *each* colour is
already a limsup cover. The colour can therefore be chosen later. -/
theoremₛ code_null (hw : M.IsOmega w) (py : pow P w) (alpha : Alphabet_d pairs w E)
    (part : Partition_d pairs w J) (small : Null_d pairs w P X) :
    ∃ f, M.IsSetFunctionFromTo pairs f w w ∧ ∀ x, M.mem x X → Recurs_d pairs w E J f x := by
  obtainₛ W,space := ⟪w ⟶ w⟫ using pairs
  let ρ := ((((Definable.nilEnv w).push w).push E).push J).push X
  let φ : BinarySchema 4 := {
    code := closedₛ covers_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j g : φ.denote ρ j g ↔ Covers_d pairs w E J X j g :=
    readₛ covers_sat_l pairs Z.1 ((ρ.push j).push g)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F,ff,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := W) (by
    intro j hj
    obtain_dep ⟨g,fg,hit⟩ := column Z hw py alpha part small hj
    exact ⟨g,(space g).mpr fg,(rel j g).mpr hit⟩)
  have fn j g (jg : ent j g F) := (space g).mp (ff.output_mem_of_pairMember jg)
  obtainₛ f,fg,read := ⟪i ∈ w ↦ v ∈ w | ∃ j g, entry_sat_l(i,j,J) ∧
    entry_sat_l(j,g,F) ∧ entry_sat_l(i,v,g)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨j,hj,ij⟩ := part.1.2.2 i hi
    obtain_dep ⟨g,_,jg⟩ := ff.2.2 j hj
    obtain_dep ⟨v,_,iv⟩ := (fn j g jg).2.2 i hi
    exact ⟨v,j,g,ij,jg,iv⟩
  case unique =>
    rintro i _ u v ⟨j,g,ij,jg,iu⟩ ⟨k,h,ik,kh,iv⟩
    have eq := part.1.1.2 i j k ij ik
    subst k
    have same := ff.1.2 j g h jg kh
    subst h
    exact (fn j g jg).1.2 i u v iu iv
  case bound =>
    rintro i v _ ⟨j,g,_,jg,iv⟩
    exact (fn j g jg).output_mem_of_pairMember iv
  refine ⟨f,fg,?_⟩
  intro x hx j hj k hk
  obtain_dep ⟨g,_,jg⟩ := ff.2.2 j hj
  obtain_dep ⟨i,hi,ik,ij,v,iv,hit⟩ := (rel j g).mp (pick j g jg) x hx k hk
  exact ⟨i,hi,ik,ij,v,(read i v).mpr ⟨hi,j,g,ij,jg,iv⟩,hit⟩

/-- The geometric series behind one code, before taking the limsup.
Restricted random forcing also uses its individual open tails. -/
theoremₛ code_series (hw : M.IsOmega w) (py : pow P w) (alpha : Alphabet_d pairs w E)
    (fn : M.IsSetFunctionFromTo pairs f w w) :
    ∃ F, Series pairs w P F ∧ ∀ i U, ent i U F ↔
      M.mem i w ∧ ∃ v, ent i v f ∧ Letter_d pairs P E i v U := by
  obtainₛ Q,pq := ⟪𝒫(P)⟫
  obtainₛ F,ff,read := ⟪i ∈ w ↦ U ∈ Q | ∃ v, entry_sat_l(i,v,f) ∧
    letter_sat_l(P,E,i,v,U)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨v,_,iv⟩ := fn.2.2 i hi
    obtain_dep ⟨U,h⟩ := letter Z P E i v
    exact ⟨U,v,iv,h⟩
  case unique =>
    rintro i _ U V ⟨v,iv,a⟩ ⟨u,iu,b⟩
    have eq := fn.1.2 i v u iv iu
    subst u
    exact Z.1.eq_of_same_members U V fun x => (a x).trans (b x).symm
  case bound => exact fun _ U _ ⟨_,_,h⟩ => (pq U).mpr fun x e => ((h x).mp e).1
  have paid i U j (s : M.SuccessorOf j i) (iu : ent i U F) :
      Clopen_d M w P U ∧ Tiny_d pairs w j U := by
    obtain_dep ⟨_,v,_,law⟩ := (read i U).mp iu
    exact decode Z hw py alpha s law
  have series : Series pairs w P F := by
    refine ⟨fun i U V _ => ff.1.2 i U V,?_,fun i j U _ sj _ iu =>
      light Z P (paid i U j sj iu).2⟩
    intro i U hi iu
    obtain_dep ⟨j,s,_⟩ := hw.1.2 i hi
    exact open_of_clopen (paid i U j s iu).1
  exact ⟨F,series,read⟩

theoremₛ null_of_code (hw : M.IsOmega w) (py : pow P w) (alpha : Alphabet_d pairs w E)
    (sub : M.MemberSubset X P) (fn : M.IsSetFunctionFromTo pairs f w w)
    (all : ∀ x, M.mem x X → Recurs_d pairs w E J f x) : Null_d pairs w P X := by
  obtain_dep ⟨F,series,read⟩ := code_series Z hw py alpha fn
  apply limsup_null Z hw py series sub
  intro x hx k hk
  obtain_dep ⟨i,hi,ik,_,v,iv,hit⟩ := all x hx k hk k hk
  obtain_dep ⟨U,law⟩ := letter Z P E i v
  exact ⟨i,hi,ik,U,(read i U).mpr ⟨hi,v,iv,law⟩,(law x).mpr ⟨sub x hx,hit⟩⟩

theoremₛ tests_iff (hw : M.IsOmega w) (py : pow P w) (alpha : Alphabet_d pairs w E)
    (part : Partition_d pairs w J) (sub : M.MemberSubset X P) :
    Null_d pairs w P X ↔ ∃ f, M.IsSetFunctionFromTo pairs f w w ∧
      ∀ x, M.mem x X → Recurs_d pairs w E J f x :=
  ⟨code_null Z hw py alpha part,fun ⟨_,fn,h⟩ => null_of_code Z hw py alpha sub fn h⟩

end RandomCode
end InfinitaryCombinatorics.CountableSupport
