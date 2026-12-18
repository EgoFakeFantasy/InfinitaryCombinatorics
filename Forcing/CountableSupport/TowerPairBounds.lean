import TowerPairFusion

/-! Read simultaneous vertex bounds subject to all edge inequalities. -/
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

variable (M : Structure.{u}) in
private set_predicate Value_d / value_m (A f i n x) in M :=
  ⟪∃ k, seen_sat_l(A,i,n,k) ∧ seen_sat_l(f,n,k,x)⟫

def Bounded (I : kpair_convention_l.Interpretation M) (w s p X C e R : M.Domain) : Prop :=
  ∀ i j, M.mem j p → M.mem i j → Along I w s (fun n =>
    ∃ x y c, Node_d M X i n x ∧ Node_d M X j n y ∧ Price_d M C e R i j n c ∧
      (M.MemberSubset x c ∨ M.MemberSubset y c))

private theoremₛ values (hw : M.IsOmega w) (mark : Markers pairs w p A H)
    (fn : seq f u) (typed : ∀ n d, ent n d f → ∃ h, ent n h H ∧ func d h h) :
    ∃ X, Paths M H X ∧ ∀ i n x, M.mem i p → (Node_d M X i n x ↔ Value_d M A f i n x) := by
  apply path_family Z (q := Value_d M A f) hw mark.width
  · intro Y
    obtainₛ X,read := ⟪z ∈ Y | ∃ i n x, vertex_sat_l(z,i,n,x) ∧ value_sat_l(A,f,i,n,x)⟫
    exact ⟨X,read⟩
  · rintro i n x ⟨_,_,d,nd,kx⟩
    obtain_dep ⟨h,nh,fd⟩ := typed n d nd
    exact ⟨h,nh,fd.output_mem_of_pairMember kx⟩
  rintro i n x y ⟨k,ki,d,nd,kx⟩ ⟨l,li,b,nb,ly⟩
  have eq := Markers.single Z mark ki li
  have ed := fn.1.2 n d b nd nb
  subst l b
  obtain_dep ⟨_,_,fd⟩ := typed n d nd
  exact fd.1.2 k x y kx ly

/-- Each row gives a lower bound on all earlier vertices.
Simultaneously read the label at the ordered pair of markers. -/
private theoremₛ read_edge (hw : M.IsOmega w) (po : ord p) (mark : Markers pairs w p A H)
    (sp : Space pairs H D) (tr : trace p t) (ut : fe u t)
    (typed : ∀ n d, ent n d f → ∃ h, ent n h H ∧ func d h h)
    (adm : ∀ i, M.mem i p → along u (fun n => ∃ d, ent n d f ∧ Allow_d M A F i n d))
    (read : ∀ i n x, M.mem i p → (Node_d M X i n x ↔ Value_d M A f i n x))
    (hj : M.mem j p) (ij : M.mem i j) :
    along u (fun n => ∃ l x y c, Seen_d M A j n l ∧ Node_d M X i n x ∧ Node_d M X j n y ∧
      sub l x ∧ Price_d M C e R i j n c ∧ (sub x c ∨ sub y c)) := by
  have links := Along.restrict Z hw (tr.links i j hj ij) ut
  apply Along.mono Z (Along.both Z hw links (adm j hj))
  rintro n ⟨⟨S,Y,fs,fy,k,l,c,v,G,b,J,ki,lj,kl,price,_,yb,edge⟩,
    d,nd,Y',l',b',J',fy',lj',yb',low,safe⟩
  have eq := Traces.single Z tr fy' fy
  have el := Markers.single Z mark lj' lj
  subst Y' l'
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M yb yb'
  obtain_dep ⟨h,nh,fd⟩ := typed n d nd
  have row : State_d M A F j n l b J := ⟨lj,Y,fy,yb⟩
  have lh := (state_space Z sp tr nh row).1.output_mem_of_pairMember edge.2.2.1
  have kh := ((hw.isOrdinal kp).mem (mark.width.output_mem_of_pairMember nh)).transitive l lh k kl
  obtain_dep ⟨x,_,kx⟩ := fd.2.2 k kh
  obtain_dep ⟨y,_,ly⟩ := fd.2.2 l lh
  exact ⟨l,x,y,c,lj,(read i n x (po.transitive j hj i ij)).mpr ⟨k,ki,d,nd,kx⟩,
    (read j n y hj).mpr ⟨l,lj,d,nd,ly⟩,low k l x edge.2.2.1 kx,price,
    safe k l x y c kl (fun _ => id) kx ly edge.2.2.2⟩

/-- One path at each vertex. Every path dominates every marker,
while on every edge the smaller value stays below its price. -/
theoremₛ bounds (hw : M.IsOmega w) (pn : PAt_d pairs w p) (closed : Closed pairs w p)
    (hs : inf s) (mark : Markers pairs w p A H) (paths : Paths M H R)
    (color : Colors pairs p κ C) (down : Down pairs w s p R κ e) (cross : Cross pairs w s p A R) :
    ∃ u X, inf u ∧ fe u s ∧ Paths M H X ∧ Cross pairs w u p A X ∧ Bounded pairs w u p X C e R := by
  obtain_dep ⟨D,spaces,sp⟩ := space Z hw mark.width
  obtain_dep ⟨t,F,ht,ts,tr⟩ := tables Z hw pn closed hs mark paths color down cross spaces sp
  obtain_dep ⟨L,alph,word⟩ := words Z hw mark.width mark.width
  obtain_dep ⟨u,f,hu,ut,fn,cells,adm⟩ := assignments Z hw pn closed ht mark sp tr alph
    (fun n h d nh => word n h h d nh nh)
  have typed n d (nd : ent n d f) : ∃ h, ent n h H ∧ func d h h := by
    obtain_dep ⟨h,_,nh⟩ := mark.width.2.2 n (hu.1 n ((fn.2 n).mpr ⟨d,nd⟩))
    exact ⟨h,nh,(word n h h d nh nh).mp (cells n d nd)⟩
  obtain_dep ⟨X,px,read⟩ := values Z hw mark fn typed
  have low := below Z hw ut
  have pair {i j} (hj : M.mem j p) (ij : M.mem i j) :=
    read_edge Z hw pn.1.1 mark sp tr low typed adm read hj ij
  refine ⟨u,X,hu,fe_subset_trans_l pairs zf hw low ts,px,?_,?_⟩
  · intro i j hi hj
    have more : ∃ a, M.mem a p ∧ M.mem i a ∧ M.mem j a := by
      rcases pn.1.1.compare_eq_l Z.1 hi hj with rfl | lt | gt
      · obtain_dep ⟨a,ha,ia⟩ := (p_limit Z hw pn).2.2 _ hi
        exact ⟨a,ha,ia,ia⟩
      · obtain_dep ⟨a,ha,ja⟩ := (p_limit Z hw pn).2.2 _ hj
        exact ⟨a,ha,(pn.1.1.mem ha).transitive j ja i lt,ja⟩
      obtain_dep ⟨a,ha,ia⟩ := (p_limit Z hw pn).2.2 _ hi
      exact ⟨a,ha,ia,(pn.1.1.mem ha).transitive i ia j gt⟩
    obtain_dep ⟨a,ha,ia,ja⟩ := more
    have inc := Along.restrict Z hw (Markers.ordered Z mark hi ha ia) (below Z hw hu.1)
    apply Along.mono Z (Along.both Z hw inc (pair ha ja))
    rintro n ⟨⟨k,b,ki,ba,kb⟩,l,x,_,_,la,xj,_,lx,_⟩
    have eq := Markers.single Z mark ba la
    subst b
    have ol := (hw.isOrdinal kp).mem (Markers.nat Z mark la)
    exact ⟨k,x,ki,xj,fun z hz => lx z (ol.transitive k kb z hz)⟩
  intro i j hj ij
  apply Along.mono Z (pair hj ij)
  rintro n ⟨_,x,y,c,_,xi,yj,_,pc,ok⟩
  exact ⟨x,y,c,xi,yj,pc,ok⟩

end Pairs

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
