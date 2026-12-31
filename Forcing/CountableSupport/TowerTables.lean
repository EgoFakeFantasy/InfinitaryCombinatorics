import TowerRequests
import SlalomCodes
import TowerMarkers

/-! Finite words, requests on intervals, and extension by a constant tail. -/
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

include Z in
theoremₛ sub_eq (a : sub x y) (b : sub y x) : x = y :=
  Z.1.eq_of_same_members x y fun n => ⟨a n,b n⟩

include Z in
theoremₛ le_lt (ox : ord x) (oz : ord z) (xy : sub x y) (yz : M.mem y z) : M.mem x z := by
  rcases KP.ordinal_trichotomy_l kp ox (oz.mem yz) with rfl | lt | gt
  · exact yz
  · exact oz.transitive y yz x lt
  exact (KP.mem_irrefl_d kp y (xy y gt)).elim

theoremₛ Markers.nat (a : Markers pairs w p A H) (v : Seen_d M A i n x) : M.mem x w := by
  obtain_dep ⟨f,hf,nx⟩ := v
  exact (a.rows i f hf).output_mem_of_pairMember nx

variable (I : kpair_convention_l.Interpretation M) in
private set_predicate Space_d / space_m (H L n X) in M using I :=
  ⟪∃ h l, entry_sat_l(n,h,H) ∧ entry_sat_l(n,l,L) ∧ Formula.satisfies_isFunctionSpace_iff(X,h,l)⟫

/-- Products of finite alphabets on two varying sequences of finite lengths. -/
theoremₛ words (hw : M.IsOmega w) (fh : func H w w) (fl : func L w w) :
    ∃ D, Fibres pairs w D ∧ ∀ n h l f, ent n h H → ent n l L →
      (Cell_d M D n f ↔ func f h l) := by
  let ρ := ((Definable.nilEnv w).push H).push L
  let φ : BinarySchema 2 := {
    code := closedₛ space_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n X : φ.denote ρ n X ↔ Space_d pairs H L n X :=
    readₛ space_sat_l pairs Z.1 ((ρ.push n).push X)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨_,D,fn,all⟩ := ZFC.collect_choice_l pairs Z φ ρ w (by
    intro n hn
    obtain_dep ⟨h,_,nh⟩ := fh.2.2 n hn
    obtain_dep ⟨l,_,nl⟩ := fl.2.2 n hn
    obtainₛ X,r := ⟪h ⟶ l⟫ using pairs
    exact ⟨X,(rel n X).mpr ⟨h,l,nh,nl,r⟩⟩)
  refine ⟨D,⟨⟨fn.1,fn.2.1⟩,?_⟩,?_⟩
  · intro n X nx
    obtain_dep ⟨h,l,nh,nl,r⟩ := (rel n X).mp (all n X nx)
    exact Narrow.finite_words Z hw (fh.output_mem_of_pairMember nh) (fl.output_mem_of_pairMember nl) r
  intro n h l f nh nl
  obtain_dep ⟨X,_,nx⟩ := fn.2.2 n (fh.input_mem_of_pairMember nh)
  obtain_dep ⟨a,b,na,nb,r⟩ := (rel n X).mp (all n X nx)
  have e := fh.1.2 n a h na nh
  have e' := fl.1.2 n b l nb nl
  subst a b
  exact ⟨fun ⟨Y,ny,fy⟩ => (r f).mp (fn.1.2 n Y X ny nx ▸ fy),
    fun ff => ⟨X,nx,(r f).mpr ff⟩⟩

namespace Tables
section
variable (M : Structure.{u})

set_predicate Copy_d / copy_m (a f g) in M :=
  ⟪∀ k x, k ⊆ a → entry_sat_l(k,x,f) → entry_sat_l(k,x,g)⟫

set_predicate Run_d / run_m (B i a b f) in M :=
  ⟪∀ k x, a ⊆ k → k ⊆ b → entry_sat_l(k,x,f) → request_sat_l(B,i,x)⟫

set_predicate Start_d / start_m (A B i n f) in M :=
  ⟪∃ a x, seen_sat_l(A,i,n,a) ∧ entry_sat_l(a,x,f) ∧ request_sat_l(B,i,x)⟫

set_predicate Join_d / join_m (A B i j n f g) in M :=
  ⟪∃ a b, seen_sat_l(A,i,n,a) ∧ seen_sat_l(A,j,n,b) ∧ a ⊆ b ∧ Copy_d(a,f,g) ∧ Run_d(B,i,a,b,g)⟫
end

def Space (I : kpair_convention_l.Interpretation M) (H D : M.Domain) : Prop :=
  ∀ n h f, Entry_d M n h H → (Cell_d M D n f ↔ M.IsSetFunctionFromTo I f h n)

theoremₛ space (hw : M.IsOmega w) (fh : func H w w) :
    ∃ D, Fibres pairs w D ∧ Space pairs H D := by
  let ρ := Definable.nilEnv w
  obtain_dep ⟨L,fl,id'⟩ := ZFC.uniformize_formula_l pairs Z BinarySchema.identityValue ρ
    (X := w) (Y := w) (fun n hn => ⟨n,hn,(Formula.denote_identityValue_iff Z.1 ρ n n).mpr rfl⟩)
  obtain_dep ⟨D,spaces,read⟩ := words Z hw fh fl
  refine ⟨D,spaces,?_⟩
  intro n h f nh
  obtain_dep ⟨l,_,nl⟩ := fl.2.2 n (fh.input_mem_of_pairMember nh)
  have eq := (Formula.denote_identityValue_iff Z.1 ρ n l).mp (id' n l nl)
  subst l
  exact read n h n f nh nl

theoremₛ self (fn : M.IsSetFunction pairs f) (h : Start_d M A B i n f) : Join_d M A B i i n f f := by
  obtain_dep ⟨a,x,v,ax,ok⟩ := h
  refine ⟨a,a,v,v,fun _ => id,fun _ _ _ => id,?_⟩
  intro k y ak ka ky
  have eq := sub_eq Z ak ka
  subst k
  exact fn.2 a x y ax ky ▸ ok

theoremₛ splice (ff : func f h n) (xn : M.mem x n) (b : M.Domain) :
    ∃ g, func g h n ∧ Copy_d M b f g ∧ ∀ k, M.mem k h → ¬ sub k b → ent k x g := by
  obtainₛ g,fg,law := ⟪k ∈ h ↦ y ∈ n | (k ⊆ b ∧ entry_sat_l(k,y,f)) ∨
    (¬ k ⊆ b ∧ y = x)⟫ using pairs
  case total =>
    intro k hk
    by_cases kb : sub k b
    · obtain_dep ⟨y,_,ky⟩ := ff.2.2 k hk
      exact ⟨y,.inl ⟨kb,ky⟩⟩
    exact ⟨x,.inr ⟨kb,rfl⟩⟩
  case unique =>
    rintro k _ u v (⟨a,y⟩ | ⟨a,rfl⟩) (⟨b,z⟩ | ⟨b,rfl⟩)
    · exact ff.1.2 k u v y z
    · exact (b a).elim
    · exact (a b).elim
    exact rfl
  case bound =>
    rintro k y _ (⟨_,ky⟩ | ⟨_,rfl⟩)
    · exact ff.output_mem_of_pairMember ky
    exact xn
  exact ⟨g,fg,fun k y kb ky => (law k y).mpr ⟨ff.input_mem_of_pairMember ky,.inl ⟨kb,ky⟩⟩,
    fun k kh kb => (law k x).mpr ⟨kh,.inr ⟨kb,rfl⟩⟩⟩

end Tables

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
