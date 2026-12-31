import TowerRequests
import TowerPaths

/-! Comparisons on products of finite orders after refinement. -/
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

section
variable (M : Structure.{u})

private set_predicate Test_d / test_m (X Y z n) in M :=
  ⟪∃ i j x y, kpair_sat_l(z,i,j) ∧ node_sat_l(X,i,n,x) ∧ node_sat_l(Y,j,n,y) ∧ x ⊆ y⟫
end

section
variable (I : kpair_convention_l.Interpretation M)
set_predicate Le_d / le_m (w s X Y i j) in M using I :=
  ⟪∃ E, finite_sat_l(w,E) ∧ ∀ n ∈ s, n ∉ E →
    ∃ x y, node_sat_l(X,i,n,x) ∧ node_sat_l(Y,j,n,y) ∧ x ⊆ y⟫

set_predicate Over_d / over_m (w s X Y i j) in M using I :=
  ⟪∃ E, finite_sat_l(w,E) ∧ ∀ n ∈ s, n ∉ E →
    ∃ x y, node_sat_l(X,i,n,x) ∧ node_sat_l(Y,j,n,y) ∧ y ∈ x⟫
end

theoremₛ le_trans (hw : M.IsOmega w) (paths : Paths M H Y)
    (h : Le_d pairs w s X Y i j) (g : Le_d pairs w s Y R j k) :
    Le_d pairs w s X R i k :=
  Under.trans Z hw (P' := Node_d M X i) (Q' := Node_d M Y j) (R' := Node_d M R k)
    (paths.unique j) h g

theoremₛ over_not_le (hw : M.IsOmega w) (hs : inf s)
    (u : Paths M H X) (v : Paths M H Y)
    (h : Over_d pairs w s X Y i j) (g : Le_d pairs w s X Y i j) : False := by
  obtain_dep ⟨n,_,⟨x,y,xi,yj,yx⟩,a,b,ai,bj,ab⟩ := Along.live Z hs (Along.both Z hw
    (show along s (fun n => ∃ x y, Node_d M X i n x ∧ Node_d M Y j n y ∧ M.mem y x) from h)
    (show along s (fun n => ∃ a b, Node_d M X i n a ∧ Node_d M Y j n b ∧ sub a b) from g))
  have ex := u.unique i n a x ai xi
  have ey := v.unique j n b y bj yj
  subst a b
  exact KP.mem_irrefl_d kp y (ab y yx)

/-- Decide p² comparisons on one infinite support. Both sides only
need to be defined eventually, separately for each index. -/
theoremₛ compare_paths (hw : M.IsOmega w) (pn : PAt_d pairs w p) (closed : Closed pairs w p)
    (hs : inf s) (fh : func H w w) (u : Paths M H X) (v : Paths M H Y)
    (left : Cross pairs w s p A X) (right : Cross pairs w s p A Y) :
    ∃ t, inf t ∧ fe t s ∧ ∀ i j, M.mem i p → M.mem j p →
      Le_d pairs w t X Y i j ∨ Over_d pairs w t X Y i j := by
  obtainₛ U,box := ⟪p × p⟫ using pairs
  have size := ZF.infinite_product_l pairs zf hw (p_infinite Z hw pn) (self_card Z p) (self_card Z p) box
  let ρ := ((Definable.nilEnv w).push X).push Y
  let φ : BinarySchema 2 := {
    code := closedₛ test_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel z n : φ.denote ρ z n ↔ Test_d M X Y z n :=
    readₛ test_sat_l M Z.1 ((ρ.push z).push n)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨t,ht,ts,dec⟩ := decide_tests Z hw pn.1.1 closed hs size φ ρ rel
  refine ⟨t,ht,ts,?_⟩
  intro i j hi hj
  obtain_dep ⟨z,c⟩ := (pairs).total i j
  rcases dec z ((box z).mpr ⟨i,hi,j,hj,c⟩) with le | gt
  · left
    change Under pairs w t (Node_d M X i) (Node_d M Y j)
    apply Along.mono Z le
    rintro n ⟨k,l,x,y,d,nx,ny,xy⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c d
    exact ⟨x,y,nx,ny,xy⟩
  right
  change along t (fun n => ∃ x y, Node_d M X i n x ∧ Node_d M Y j n y ∧ M.mem y x)
  have a := Under.restrict Z hw (left i i hi hi) ts
  have b := Under.restrict Z hw (right j j hj hj) ts
  apply Along.mono Z (Along.both Z hw gt (Along.both Z hw a b))
  rintro n ⟨no,⟨_,x,_,nx,_⟩,_,y,_,ny,_⟩
  have ox := (hw.isOrdinal kp).mem (Paths.nat Z hw fh u nx).2
  have oy := (hw.isOrdinal kp).mem (Paths.nat Z hw fh v ny).2
  refine ⟨x,y,nx,ny,?_⟩
  rcases KP.ordinal_trichotomy_l kp ox oy with eq | l | g
  · subst y
    exact (no ⟨i,j,x,x,c,nx,ny,fun _ => id⟩).elim
  · exact (no ⟨i,j,x,y,c,nx,ny,oy.transitive.memberSubset l⟩).elim
  exact g

theoremₛ linearly_order (hw : M.IsOmega w) (pn : PAt_d pairs w p) (closed : Closed pairs w p)
    (hs : inf s) (fh : func H w w) (paths : Paths M H R) (cross : Cross pairs w s p A R) :
    ∃ t, inf t ∧ fe t s ∧ ∀ i j, M.mem i p → M.mem j p →
      Le_d pairs w t R R i j ∨ Le_d pairs w t R R j i := by
  obtain_dep ⟨t,ht,ts,all⟩ := compare_paths Z hw pn closed hs fh paths paths cross cross
  refine ⟨t,ht,ts,fun i j hi hj => (all i j hi hj).imp_right ?_⟩
  intro high
  change along t (fun n => ∃ x y, Node_d M R i n x ∧ Node_d M R j n y ∧ M.mem y x) at high
  change Under pairs w t (Node_d M R j) (Node_d M R i)
  apply Along.mono Z high
  rintro n ⟨x,y,nx,ny,yx⟩
  exact ⟨y,x,ny,nx,((hw.isOrdinal kp).mem (Paths.nat Z hw fh paths nx).2).transitive.memberSubset yx⟩

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
