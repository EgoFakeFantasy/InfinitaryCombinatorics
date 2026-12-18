import TowerCoinitial

/-! Interpolation for a last right endpoint and for equal lengths. -/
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

theoremₛ use_path (hw : M.IsOmega w) (hs : inf s) (fh : func H w w) (paths : Paths M H X)
    (low : ∀ j, M.mem j p → Under pairs w s (Seen_d M A j) (Node_d M X i))
    (high : ∀ j, M.mem j p → Le_d pairs w s X R i j) : Interpolates pairs w s p A R := by
  obtain_dep ⟨d,fd,eq⟩ := slice Z hw fh paths i
  refine ⟨s,d,hs,reflexive Z hw s,fd,?_,?_,?_⟩
  · intro n x h
    change graph M d n x at h
    rw [eq] at h
    exact (Paths.nat Z hw fh paths h).2
  · rw [eq]
    exact low
  rw [eq]
  exact high

/-- Finite coinitiality includes the nonstandard finite case. -/
theoremₛ finite_end (hw : M.IsOmega w) (pn : PAt_d pairs w p)
    (hs : inf s) (mark : Markers pairs w p A H) (paths : Paths M H R)
    (cross : Cross pairs w s p A R) (kw : M.mem κ w) (e' : Down pairs w s p R κ e) :
    Interpolates pairs w s p A R := by
  obtain_dep ⟨i,hi⟩ := (p_limit Z hw pn).2.1
  obtain_dep ⟨k,y,ky,_⟩ := e'.co i hi
  have o := (hw.isOrdinal kp).mem kw
  obtain_dep ⟨m,hm,last⟩ := ZF.finite_max_l pairs zf hw o (show fin κ from ⟨κ,kw,self_card Z κ⟩)
    (fun _ => id) ⟨k,e'.fn.input_mem_of_pairMember ky⟩
  obtain_dep ⟨a,ha,ma⟩ := e'.fn.2.2 m hm
  apply use_path Z hw hs mark.width paths (i := a) (fun j hj => cross j a hj ha)
  intro j hj
  obtain_dep ⟨l,b,lb,bj⟩ := e'.co j hj
  have lm : sub l m := by
    rcases last l (e'.fn.input_mem_of_pairMember lb) with lt | rfl
    · exact (o.mem hm).transitive.memberSubset lt
    exact fun _ => id
  exact le_trans Z hw paths (e'.le l m b a lm lb ma) bj

variable (M : Structure.{u}) in
private set_predicate Inside_d / inside_m (A R e i n x) in M :=
  ⟪∃ j a b, entry_sat_l(i,j,e) ∧ seen_sat_l(A,i,n,a) ∧ node_sat_l(R,j,n,b) ∧ a ⊆ x ∧ x ⊆ b⟫

variable (M : Structure.{u}) in
private set_predicate IntervalCode_d / intervalCode_m (A R e H s E j k) in M :=
  ⟪∃ n ∈ s, ∃ x, tag_sat_l(H,E,k,n,x) ∧ inside_sat_l(A,R,e,j,n,x)⟫

/-- When both sides have length p, the closed intervals already form
a descending chain modulo finite. The alphabet at n is H(n) itself. -/
theoremₛ balanced (hw : M.IsOmega w) (pn : PAt_d pairs w p) (closed : Closed pairs w p)
    (hs : inf s) (mark : Markers pairs w p A H) (paths : Paths M H R)
    (cross : Cross pairs w s p A R) (e' : Down pairs w s p R p e) :
    Interpolates pairs w s p A R := by
  have spaces : Fibres pairs w H := ⟨⟨mark.width.1,mark.width.2.1⟩,
    fun n h nh => ⟨h,mark.width.output_mem_of_pairMember nh,self_card Z h⟩⟩
  have sel : Selects pairs w s H p (Inside_d M A R e) := by
    apply chain_select Z hw pn.1.1 closed pn.1.1 (self_card Z p) (p_limit Z hw pn).2.1 spaces hs
    · intro E
      let ρ := ((((((Definable.nilEnv w).push A).push R).push e).push H).push s).push E
      let φ : BinarySchema 6 := {
        code := closedₛ intervalCode_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
      have rel j k : φ.denote ρ j k ↔ IntervalCode_d M A R e H s E j k :=
        readₛ intervalCode_sat_l M Z.1 ((ρ.push j).push k)
          (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
      obtain_dep ⟨_,_,H,fn,read⟩ := ZF.fiber_function_l pairs zf φ ρ p w
      refine ⟨H,⟨fn.1,fn.2.1⟩,?_⟩
      intro j A ja k
      exact (((read j A).mp ja).2 k).trans (and_congr_right fun _ => rel j k)
    · intro i hi
      obtain_dep ⟨j,hj,ij⟩ := e'.fn.2.2 i hi
      apply Along.mono Z (cross i j hi hj)
      rintro n ⟨a,b,ai,bj,ab⟩
      exact ⟨b,paths.slot j n b bj,j,a,b,ij,ai,bj,ab,fun _ => id⟩
    intro i j hj ij
    have hi := pn.1.1.transitive j hj i ij
    obtain_dep ⟨u,_,iu⟩ := e'.fn.2.2 i hi
    obtain_dep ⟨v,_,jv⟩ := e'.fn.2.2 j hj
    have le : Under pairs w s (Node_d M R v) (Node_d M R u) :=
      e'.le i j u v ((pn.1.1.mem hj).transitive.memberSubset ij) iu jv
    have lt := Along.restrict Z hw (Markers.ordered Z mark hi hj ij) (below Z hw hs.1)
    apply Along.mono Z (Along.both Z hw lt le)
    rintro n ⟨⟨a,b,ai,bj,ab⟩,c,d,cv,du,cd⟩ x _ ⟨k,l,m,jk,lj,mk,lx,xm⟩
    have eq := e'.fn.1.2 j k v jk jv
    subst k
    have el := Markers.single Z mark lj bj
    have em := paths.unique v n m c mk cv
    subst l m
    have ob := (hw.isOrdinal kp).mem (Markers.nat Z mark bj)
    exact ⟨u,a,d,iu,ai,du,fun z hz => lx z (ob.transitive a ab z hz),fun z hz => cd z (xm z hz)⟩
  obtain_dep ⟨t,d,ht,ts,fd,cells,all⟩ := sel
  have lt := below Z hw ts
  refine ⟨t,d,ht,lt,fd.1,?_,?_,?_⟩
  · intro n x nx
    obtain_dep ⟨h,nh,xh⟩ := cells n x nx
    exact (hw.isOrdinal kp).transitive h (mark.width.output_mem_of_pairMember nh) x xh
  · intro i hi
    apply Along.mono Z (all i hi)
    rintro n ⟨x,nx,_,a,_,_,ai,_,ax,_⟩
    exact ⟨a,x,ai,nx,ax⟩
  intro j hj
  obtain_dep ⟨i,u,iu,uj⟩ := e'.co j hj
  have le : Under pairs w s (Node_d M R u) (Node_d M R j) := uj
  apply Under.trans Z hw (paths.unique u) _ (Under.restrict Z hw le lt)
  apply Along.mono Z (all i (e'.fn.input_mem_of_pairMember iu))
  rintro n ⟨x,nx,k,_,b,ik,_,bk,_,xb⟩
  exact ⟨x,b,nx,e'.fn.1.2 i k u ik iu ▸ bk,xb⟩

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
