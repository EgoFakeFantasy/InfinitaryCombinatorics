import TowerComparison
import TowerFusion

/-! A decreasing coinitial sequence for the right side of a putative gap. -/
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
variable (I : kpair_convention_l.Interpretation M)

private set_predicate Coinitial_d / coinitial_m (w s p R U) in M using I :=
  ⟪U ⊆ p ∧ ∀ j ∈ p, ∃ i ∈ U, le_sat_l(w,s,R,R,i,j)⟫

private set_predicate CoinitialSize_d / coinitialSize_m (w s p R κ) in M using I :=
  ⟪∃ U, Formula.satisfies_cardinalLessOrEqual_iff(U,κ) ∧ Coinitial_d(w,s,p,R,U)⟫

private set_predicate Earlier_d / earlier_m (w s p R g i x) in M using I :=
  ⟪x ∈ p ∧ ∃ y, entry_sat_l(i,y,g) ∧ le_sat_l(w,s,R,R,x,y)⟫

private set_predicate Descend_d / descend_m (w s p R g F y) in M using I :=
  ⟪∃ i, Formula.satisfies_isDomain_iff(i,F) ∧ Earlier_d(w,s,p,R,g,i,y) ∧
    ∀ j x, entry_sat_l(j,x,F) → le_sat_l(w,s,R,R,y,x)⟫
end

structure Down (I : kpair_convention_l.Interpretation M) (w s p R κ e : M.Domain) : Prop where
  fn : M.IsSetFunctionFromTo I e κ p
  co : ∀ j, M.mem j p → ∃ i y, Entry_d M i y e ∧ Le_d I w s R R y j
  le : ∀ i j x y, M.MemberSubset i j → Entry_d M i x e → Entry_d M j y e → Le_d I w s R R y x

local_alias "leR" => Le_d pairs w s R R

private theoremₛ choose_lower (hw : M.IsOmega w) (paths : Paths M H R)
    (total : ∀ x y, M.mem x p → M.mem y p → leR x y ∨ leR y x)
    (least : LeastSize pairs κ (Coinitial_d pairs w s p R))
    (subU : sub U p) (fg : func g κ U) (hi : M.mem i κ) (sq : seq F i)
    (vals : ∀ j x, ent j x F → Earlier_d pairs w s p R g j x) :
    ∃ y, Earlier_d pairs w s p R g i y ∧ ∀ j x, ent j x F → leR y x := by
  obtain_dep ⟨V,ran⟩ := ZF.exists_range_of_setFunction zf pairs sq.1 sq.2
  have cap := small_range Z (least.1.1.mem hi) (self_card Z i) sq.1 sq.2 ran
  have into : sub V p := fun x hx => ((ran x).mp hx).elim fun j e => (vals j x e).1
  have ex : ∃ a, M.mem a p ∧ ∀ x, M.mem x V → ¬ leR x a := by
    apply Classical.byContradiction
    intro no
    exact least.2.2 i hi V cap ⟨into,fun a ha =>
      Classical.byContradiction fun miss => no ⟨a,ha,fun x hx xa => miss ⟨x,hx,xa⟩⟩⟩
  obtain_dep ⟨a,ha,avoid⟩ := ex
  have low j x (jx : ent j x F) := (total a x ha (vals j x jx).1).resolve_right
    (avoid x ((ran x).mpr ⟨j,jx⟩))
  obtain_dep ⟨b,hb,ib⟩ := fg.2.2 i hi
  have bp := subU b hb
  rcases total a b ha bp with ab | ba
  · exact ⟨a,⟨ha,b,ib,ab⟩,low⟩
  exact ⟨b,⟨bp,b,ib,(total b b bp bp).elim id id⟩,fun j x jx => le_trans Z hw paths ba (low j x jx)⟩

/-- Choose a least coinitial family, then replace it by a decreasing
sequence. No assumption on the cofinality of p is used. -/
theoremₛ descending (hw : M.IsOmega w) (pn : PAt_d pairs w p) (paths : Paths M H R)
    (total : ∀ x y, M.mem x p → M.mem y p → leR x y ∨ leR y x) :
    ∃ κ e, M.IsCardinal pairs κ ∧ (κ = p ∨ M.mem κ p) ∧ Down pairs w s p R κ e := by
  let ρ := ((((Definable.nilEnv w).push w).push s).push p).push R
  let φ : UnarySchema 4 := {
    code := closedₛ coinitialSize_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel κ : φ.denote ρ κ ↔ CoinitialSize_d pairs w s p R κ :=
    readₛ coinitialSize_sat_l pairs Z.1 (ρ.push κ) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have refl x (hx : M.mem x p) := (total x x hx hx).elim id id
  have all : Coinitial_d pairs w s p R p := ⟨fun _ => id,fun x hx => ⟨x,hx,refl x hx⟩⟩
  obtain_dep ⟨κ,least⟩ := least_size Z (W := Coinitial_d pairs w s p R) φ ρ rel pn.1.1
    ⟨p,self_card Z p,all⟩
  have small : κ = p ∨ M.mem κ p := by
    rcases KP.ordinal_trichotomy_l kp least.1.1 pn.1.1 with eq | lt | gt
    · exact .inl eq
    · exact .inr lt
    exact (least.2.2 p gt p (self_card Z p) all).elim
  obtain_dep ⟨U,⟨u,fu⟩,subU,co⟩ := least.2.1
  obtain_dep ⟨i,hi⟩ := (p_limit Z hw pn).2.1
  obtain_dep ⟨b,hb,_⟩ := co i hi
  obtain_dep ⟨g,fg,back⟩ := ZF.injection_retract_l pairs zf fu (fun _ => id) hb
  let ρ := (((((Definable.nilEnv w).push w).push s).push p).push R).push g
  let φ : BinarySchema 5 := {
    code := closedₛ descend_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel F y : φ.denote ρ F y ↔ Descend_d pairs w s p R g F y :=
    readₛ descend_sat_l pairs Z.1 ((ρ.push F).push y)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨e,sq,vals,dec⟩ := build Z hw least.1.1 (Earlier_d pairs w s p R g)
    (fun _ _ x y => leR y x) φ ρ rel
    (fun _ _ hi sf row _ => choose_lower Z hw paths total least subU fg hi sf row)
  have fn : func e κ p := ⟨sq.1,sq.2,fun j hj =>
    ((sq.2 j).mp hj).imp fun x jx => ⟨(vals j x jx).1,jx⟩⟩
  refine ⟨κ,e,least.1,small,fn,?_,?_⟩
  · intro j hj
    obtain_dep ⟨a,ha,aj⟩ := co j hj
    obtain_dep ⟨k,hk,ak⟩ := fu.1.2.2 a ha
    obtain_dep ⟨x,_,kx⟩ := fn.2.2 k hk
    obtain_dep ⟨_,y,ky,xy⟩ := vals k x kx
    have eq := fg.1.2 k y a ky (back a k ak)
    subst y
    exact ⟨k,x,kx,le_trans Z hw paths xy aj⟩
  intro j k x y jk jx ky
  rcases least.1.1.compare_eq_l Z.1 (fn.input_mem_of_pairMember jx) (fn.input_mem_of_pairMember ky)
    with eq | lt | gt
  · subst k
    have ex := fn.1.2 j x y jx ky
    subst y
    exact refl x (fn.output_mem_of_pairMember jx)
  · exact dec j k x y lt jx ky
  exact (KP.mem_irrefl_d kp k (jk k gt)).elim

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
