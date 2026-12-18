import CantorCross

/-! Thin prefix tables code closed null sets across forcing extensions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace CantorMass
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M

section
variable (M : Structure.{u})

/-- Entry (m,t) permits prefix t of length m. There is no need for
prefix closure of R. Its body tests every level. -/
set_predicate Admits_d / admits_m (R m x) in M :=
  ⟪∃ t, t ⊆ m ∧ entry_sat_l(m,t,R) ∧ agree_sat_l(m,t,x)⟫

set_predicate Path_d / path_m (w R x) in M :=
  ⟪∀ m ∈ w, Admits_d(R,m,x)⟫

set_predicate Body_d / body_m (w P R X) in M :=
  ⟪∀ x, x ∈ X ↔ x ∈ P ∧ Path_d(w,R,x)⟫

set_predicate Closed_d / closed_m (w P X) in M :=
  ⟪X ⊆ P ∧ ∀ x ∈ P, x ∉ X → ∃ m ∈ w, ∀ y ∈ P, agree_sat_l(m,x,y) → y ∉ X⟫
end

section
variable (J : kpair_convention_l.Interpretation M)

/-- At arbitrarily small prescribed costs some level permits only
a correspondingly small fraction of all words at that level. -/
set_predicate Thin_d / thin_m (w R) in M using J :=
  ⟪∀ i ∈ w, ∃ m ∈ w, ∃ D U A, Formula.satisfies_isPowerSet_iff(D,i) ∧
    Formula.satisfies_isPowerSet_iff(U,m) ∧ upper_sat_l(D,A,U) ∧
    ∀ t, entry_sat_l(m,t,R) → t ∈ A⟫

set_predicate CompactCover_d / compactCover_m (w P A) in M using J :=
  ⟪cover_sat_l(w,P,A) ∧ ∀ X ∈ A, closed_sat_l(w,P,X)⟫
end

include Z in
theoremₛ body (w P R : M.Domain) : ∃ X, Body_d M w P R X := by
  obtainₛ X,cut := ⟪x ∈ P | path_sat_l(w,R,x)⟫
  exact ⟨X,cut⟩

theorem closed_body (read : Body_d M w P R X) : Closed_d M w P X := by
  refine ⟨fun x h => ((read x).mp h).1,?_⟩
  intro x xp out
  apply Classical.byContradiction
  intro none
  refine out ((read x).mpr ⟨xp,?_⟩)
  intro m hm
  apply Classical.byContradiction
  intro no
  refine none ⟨m,hm,?_⟩
  intro y _ e hy
  obtain ⟨t,tm,mt,h⟩ := ((read y).mp hy).2 m hm
  exact no ⟨t,tm,mt,link h (flip e)⟩

theoremₛ null_body (hw : M.IsOmega w) (power : pow P w)
    (thin : Thin_d pairs w R) (read : Body_d M w P R X) : Null_d pairs w P X := by
  refine ⟨(closed_body read).1,?_⟩
  intro i hi
  obtain_dep ⟨m,hm,D,U,A,d,u,cap,rows⟩ := thin i hi
  obtainₛ C,cut := ⟪x ∈ P | admits_sat_l(R,m,x)⟫
  have dec : Decided_d M P C m := by
    intro x hx y hy eq
    obtain_dep ⟨_,t,tm,mt,h⟩ := (cut x).mp hx
    exact (cut y).mpr ⟨hy,t,tm,mt,link h eq⟩
  have cl : Clopen_d M w P C := ⟨fun x h => ((cut x).mp h).1,m,hm,dec⟩
  obtain_dep ⟨B,b⟩ := words Z m C
  have sub : M.MemberSubset B A := by
    intro x hx
    obtain ⟨xc,xm⟩ := (b x).mp hx
    obtain_dep ⟨_,t,tm,mt,tx⟩ := (cut x).mp xc
    exact same_on Z tx tm xm ▸ rows t mt
  have tiny : Tiny_d pairs w i C :=
    ⟨D,d,start Z hw power hm dec u b (weaker Z cap (refl Z D) (inc Z sub))⟩
  refine ⟨C,open_of_clopen cl,light Z P tiny,?_⟩
  intro x hx
  obtain ⟨xp,hit⟩ := (read x).mp hx
  exact (cut x).mpr ⟨xp,hit m hm⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
