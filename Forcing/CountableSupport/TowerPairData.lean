import TowerPairRaise

/-! Simultaneous finite requirements for all vertices and pairs. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Towers
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.FilterZF
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N μ θ κ o η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "inf" => Sp_inf_d pairs w
local_alias "fe" => Fe_subset_d pairs w
local_alias "seq" => fun F i => M.IsSetFunction pairs F ∧ M.IsDomainOf pairs i F
local_alias "along" => Along pairs w
local_alias "sub" => M.MemberSubset

namespace Pairs

local_alias "trace" => fun i t => Traces pairs w D i F t (Start_d M A) (Join_d M A C e R)

section
variable (M : Structure.{u})

set_predicate State_d / state_m (A F j n k v G) in M :=
  ⟪seen_sat_l(A,j,n,k) ∧ ∃ X, seen_sat_l(F,j,n,X) ∧ kpair_sat_l(X,v,G)⟫

set_predicate Item_d / item_m (A C e R F i j n) in M :=
  ⟪∃ k l v G c, State_d(A,F,j,n,k,v,G) ∧ Valid_d(k,v,G) ∧ seen_sat_l(A,i,n,l) ∧
    k ∈ l ∧ price_sat_l(C,e,R,j,i,n,c) ∧ l ⊆ c⟫

set_predicate Pair_d / pair_m (A C e R F i j a n) in M :=
  ⟪j ∈ a → ∃ k b v G u J c l, State_d(A,F,j,n,k,v,G) ∧ State_d(A,F,a,n,b,u,J) ∧
    k ∈ b ∧ extends_sat_l(k,b,c,v,G,u,J) ∧ seen_sat_l(A,i,n,l) ∧ l ⊆ c⟫

set_predicate All_d / all_m (A C e R F U i j n) in M :=
  ⟪∀ a ∈ U, Pair_d(A,C,e,R,F,i,j,a,n)⟫
end

theoremₛ state_unique (mark : Markers pairs w p A H) (tr : trace α t)
    (x : State_d M A F i n k v G) (y : State_d M A F i n l u J) :
    k = l ∧ v = u ∧ G = J := by
  obtain_dep ⟨ki,X,fx,xv⟩ := x
  obtain_dep ⟨li,Y,fy,yu⟩ := y
  have eq := Traces.single Z tr fx fy
  subst Y
  exact ⟨Markers.single Z mark ki li,kpair_injective_l M xv yu⟩

theoremₛ state_space (sp : Space pairs H D) (tr : trace α t)
    (nh : ent n h H) (st : State_d M A F j n k v G) :
    func v h h ∧ ∃ B, M.IsFunctionSpace pairs B h h ∧ func G h B := by
  obtain_dep ⟨_,X,fx,xv⟩ := st
  obtain_dep ⟨u,J,B,xu,fu,r,gj⟩ := (sp n h X nh).mp (tr.cells j n X fx)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M xv xu
  exact ⟨fu,B,r,gj⟩

theoremₛ items (hw : M.IsOmega w) (po : ord p) (mark : Markers pairs w p A H)
    (color : Colors pairs p κ C) (down : Down pairs w s p R κ e)
    (cross : Cross pairs w s p A R) (hi : M.mem i p) (ht : inf t) (ts : fe t s)
    (tr : trace i t) (ui : sub U i) (fu : fin U) :
    along t (fun n => ∀ j, M.mem j U → Item_d M A C e R F i j n) := by
  let ρ := ((((((Definable.nilEnv w).push A).push C).push e).push R).push F).push i
  let φ : BinarySchema 6 := {
    code := closedₛ item_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j n : φ.denote ρ j n ↔ Item_d M A C e R F i j n :=
    readₛ item_sat_l M Z.1 ((ρ.push j).push n)
      (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply finite_all Z hw fu φ ρ rel
  intro j hj
  have ji := ui j hj
  have lt := Along.restrict Z hw (Markers.ordered Z mark (po.transitive i hi j ji) hi ji)
    (below Z hw ht.1)
  have bd := Under.restrict Z hw (prices Z color down cross hi hi ji) ts
  apply Along.mono Z (Along.both Z hw (tr.good j ji) (Along.both Z hw lt bd))
  rintro n ⟨⟨X,fx,k,v,G,kj,code,ok⟩,⟨b,l,bj,li,bl⟩,a,c,ai,price,ac⟩
  have eq := Markers.single Z mark bj kj
  have eq' := Markers.single Z mark ai li
  subst b a
  exact ⟨k,l,v,G,c,⟨kj,X,fx,code⟩,ok,li,bl,price,ac⟩

/-- Use internal finite intersections twice. This gives one index
working on the entire finite square, including in nonstandard models. -/
theoremₛ square (hw : M.IsOmega w) (po : ord p) (paths : Paths M H R)
    (color : Colors pairs p κ C) (down : Down pairs w s p R κ e)
    (cross : Cross pairs w s p A R) (hi : M.mem i p) (ts : fe t s)
    (tr : trace i t) (ui : sub U i) (fu : fin U) :
    along t (fun n => ∀ j, M.mem j U → All_d M A C e R F U i j n) := by
  let ρ := (((((((Definable.nilEnv w).push A).push C).push e).push R).push F).push U).push i
  let φ : BinarySchema 7 := {
    code := closedₛ all_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel j n : φ.denote ρ j n ↔ All_d M A C e R F U i j n :=
    readₛ all_sat_l M Z.1 ((ρ.push j).push n)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply finite_all Z hw fu φ ρ rel
  intro j _
  let ρ := (((((((Definable.nilEnv w).push A).push C).push e).push R).push F).push i).push j
  let φ : BinarySchema 7 := {
    code := closedₛ pair_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel a n : φ.denote ρ a n ↔ Pair_d M A C e R F i j a n :=
    readₛ pair_sat_l M Z.1 ((ρ.push a).push n)
      (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  apply finite_all Z hw fu φ ρ rel
  intro a ha
  by_cases ja : M.mem j a
  · have ai := ui a ha
    have bd := Under.restrict Z hw (prices Z color down cross hi (po.transitive i hi a ai) ja) ts
    apply Along.mono Z (Along.both Z hw (tr.links j a ai ja) bd)
    rintro n ⟨⟨X,Y,fx,fy,k,b,c,v,G,u,J,kj,ba,kb,pc,xv,yu,edge⟩,l,d,li,pd,ld⟩ _
    have eq := price_single Z color down paths pc pd
    subst d
    exact ⟨k,b,v,G,u,J,c,l,⟨kj,X,fx,xv⟩,⟨ba,Y,fy,yu⟩,kb,edge,li,ld⟩
  exact everywhere Z hw fun _ _ e => (ja e).elim

end Pairs

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
