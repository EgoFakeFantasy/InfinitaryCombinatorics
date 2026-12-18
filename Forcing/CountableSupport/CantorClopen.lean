import MassBounds
import YesMetaZFC.SetTheory.Card.PowerBound

/-! Cantor cylinders and finite-coordinate sets inside arbitrary ZFC models. -/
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

section
variable (M : Structure.{u})

/-- A point of Cantor space is its set of coordinates carrying 1. -/
set_predicate Agree_d / agree_m (n x y) in M :=
  ⟪∀ i ∈ n, i ∈ x ↔ i ∈ y⟫

set_predicate Inside_d / inside_m (P X n x) in M :=
  ⟪∀ y ∈ P, Agree_d(n,x,y) → y ∈ X⟫

set_predicate Decided_d / decided_m (P X n) in M :=
  ⟪∀ x ∈ X, Inside_d(P,X,n,x)⟫

set_predicate Clopen_d / clopen_m (w P X) in M :=
  ⟪X ⊆ P ∧ ∃ n ∈ w, Decided_d(P,X,n)⟫

set_predicate Open_d / open_m (w P X) in M :=
  ⟪X ⊆ P ∧ ∀ x ∈ X, ∃ n ∈ w, Inside_d(P,X,n,x)⟫

/-- The words of length n are read as points padded by zeros. -/
set_predicate Words_d / words_m (n X A) in M :=
  ⟪∀ x, x ∈ A ↔ x ∈ X ∧ x ⊆ n⟫

set_predicate Tube_d / tube_m (P n x C) in M :=
  ⟪∀ y, y ∈ C ↔ y ∈ P ∧ Agree_d(n,x,y)⟫
end

theorem agree_self (n x : M.Domain) : Agree_d M n x x := fun _ _ => Iff.rfl

theorem flip (h : Agree_d M n x y) : Agree_d M n y x := fun i hi => (h i hi).symm

theorem link (h : Agree_d M n x y) (j : Agree_d M n y z) :
    Agree_d M n x z := fun i hi => (h i hi).trans (j i hi)

theorem trim (nm : M.MemberSubset n m) (h : Agree_d M m x y) :
    Agree_d M n x y := fun i hi => h i (nm i hi)

theorem later (witness : Decided_d M P X n) (nm : M.MemberSubset n m) :
    Decided_d M P X m := fun _ hx _ hy h => witness _ hx _ hy (trim nm h)

theorem open_of_clopen (h : Clopen_d M w P X) : Open_d M w P X := by
  obtain ⟨sub,n,hn,d⟩ := h
  exact ⟨sub,fun _ hx => ⟨n,hn,d _ hx⟩⟩

include Z in
theoremₛ words (n X : M.Domain) : ∃ A, Words_d M n X A := by
  obtainₛ A,cut := ⟪x ∈ X | x ⊆ n⟫
  exact ⟨A,cut⟩

include Z in
theoremₛ tube (P n x : M.Domain) : ∃ C, Tube_d M P n x C := by
  obtainₛ C,cut := ⟪y ∈ P | agree_sat_l(n,x,y)⟫
  exact ⟨C,cut⟩

theorem clopen_tube (hn : M.mem n w) (cyl : Tube_d M P n x C) : Clopen_d M w P C := by
  refine ⟨fun y hy => ((cyl y).mp hy).1,n,hn,?_⟩
  exact fun a ha b hb h => (cyl b).mpr ⟨hb,link ((cyl a).mp ha).2 h⟩

include Z in
theoremₛ join_nat (hw : M.IsOmega w) (hn : M.mem n w) (hm : M.mem m w) :
    ∃ l, M.mem l w ∧ M.MemberSubset n l ∧ M.MemberSubset m l := by
  rcases (hw.isOrdinal kp).compare_eq_l Z.1 hn hm with rfl | h | h
  · exact ⟨n,hn,fun _ e => e,fun _ e => e⟩
  · exact ⟨m,hm,((hw.isOrdinal kp).mem hm).transitive.memberSubset h,fun _ e => e⟩
  exact ⟨n,hn,fun _ e => e,((hw.isOrdinal kp).mem hn).transitive.memberSubset h⟩

include Z in
theoremₛ common (hw : M.IsOmega w) (a : Clopen_d M w P A) (b : Clopen_d M w P B) :
    ∃ n, M.mem n w ∧ Decided_d M P A n ∧ Decided_d M P B n := by
  obtain_dep ⟨i,hi,da⟩ := a.2
  obtain_dep ⟨j,hj,db⟩ := b.2
  obtain_dep ⟨n,hn,il,jl⟩ := join_nat Z hw hi hj
  exact ⟨n,hn,later da il,later db jl⟩

include Z in
theoremₛ clopen_union (hw : M.IsOmega w) (a : Clopen_d M w P A) (b : Clopen_d M w P B)
    (u : ∀ x, M.mem x C ↔ M.mem x A ∨ M.mem x B) : Clopen_d M w P C := by
  obtain_dep ⟨n,hn,da,db⟩ := common Z hw a b
  refine ⟨fun x hx => ((u x).mp hx).elim (a.1 x) (b.1 x),n,hn,?_⟩
  intro x hx y hy h
  exact (u y).mpr (((u x).mp hx).imp (fun e => da x e y hy h) (fun e => db x e y hy h))

include Z in
theoremₛ clopen_inter (hw : M.IsOmega w) (a : Clopen_d M w P A) (b : Clopen_d M w P B)
    (u : ∀ x, M.mem x C ↔ M.mem x A ∧ M.mem x B) : Clopen_d M w P C := by
  obtain_dep ⟨n,hn,da,db⟩ := common Z hw a b
  refine ⟨fun x hx => a.1 x ((u x).mp hx).1,n,hn,?_⟩
  intro x hx y hy h
  obtain ⟨ha,hb⟩ := (u x).mp hx
  exact (u y).mpr ⟨da x ha y hy h,db x hb y hy h⟩

include Z in
theoremₛ clopen_diff (hw : M.IsOmega w) (a : Clopen_d M w P A) (b : Clopen_d M w P B)
    (u : ∀ x, M.mem x C ↔ M.mem x A ∧ ¬ M.mem x B) : Clopen_d M w P C := by
  obtain_dep ⟨n,hn,da,db⟩ := common Z hw a b
  refine ⟨fun x hx => a.1 x ((u x).mp hx).1,n,hn,?_⟩
  intro x hx y hy h
  obtain ⟨ha,hb⟩ := (u x).mp hx
  exact (u y).mpr ⟨da x ha y hy h,fun e => hb (db y e x (a.1 x ha) (flip h))⟩

end CantorMass
end InfinitaryCombinatorics.CountableSupport
