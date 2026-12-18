import TowerPairColumn

/-! Amalgamating all requested rows using the largest old marker. -/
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
local_alias "grid" => ∀ j, M.mem j U → All_d M A C e R F U i j n
local_alias "data" => ∀ j, M.mem j U → Item_d M A C e R F i j n

/-- The last old row agrees with every earlier row on its triangle.
In particular all requested vertices are currently at the same maximum. -/
private theoremₛ last_row (hw : M.IsOmega w) (mark : Markers pairs w p A H)
    (tr : trace i t) (all : grid) (il : Seen_d M A i n l)
    (hm : M.mem m U) (last : ∀ j, M.mem j U → M.mem j m ∨ j = m)
    (st : State_d M A F m n k v G) (fv : func v h h) (ok : Valid_d M k v G)
    (hj : M.mem j U) (r : State_d M A F j n x u J) :
    sub x k ∧ Rises_d M u v ∧ Tables.Copy_d M x J G ∧ ent x k v := by
  rcases last j hj with lt | rfl
  · obtain_dep ⟨xk,_,e,_⟩ := edge Z mark tr il all hj hm lt r st
    exact ⟨((hw.isOrdinal kp).mem (Markers.nat Z mark st.1)).transitive.memberSubset xk,
      e.1,e.2.1,e.2.2.1⟩
  obtain ⟨rfl,rfl,rfl⟩ := state_unique Z mark tr r st
  exact ⟨fun _ => id,fun a b c ab ac => (fv.1.2 a b c ab ac) ▸ (show sub b b from fun _ => id),
    fun _ _ _ => id,ok.2.1⟩

theoremₛ extend (hw : M.IsOmega w) (po : ord i) (ui : sub U i)
    (mark : Markers pairs w p A H) (paths : Paths M H R)
    (sp : Space pairs H D) (tr : trace i t)
    (nh : ent n h H) (il : Seen_d M A i n l) (lh : M.mem l h)
    (rows : data) (all : grid) (hm : M.mem m U) (last : ∀ j, M.mem j U → M.mem j m ∨ j = m) :
    ∃ Y, Cell_d M D n Y ∧ Start_d M A i n Y ∧
      ∀ j, M.mem j U → ∃ X, Seen_d M F j n X ∧ Join_d M A C e R j i n X Y := by
  obtain_dep ⟨k,b,v,G,_,st,ok,ib,kl,_⟩ := rows m hm
  have eq := Markers.single Z mark ib il
  subst b
  obtain_dep ⟨fv,B,space,fg⟩ := state_space Z sp tr nh st
  have oh := (hw.isOrdinal kp).mem (mark.width.output_mem_of_pairMember nh)
  have atTop {j x u J} (hj : M.mem j U) (r : State_d M A F j n x u J) :=
    last_row Z hw mark tr all il hm last st fv ok hj r
  obtainₛ T,pick := ⟪x ∈ h | x = l ∨ ∃ j ∈ U, seen_sat_l(A,j,n,x)⟫
  have selected x (xt : M.mem x T) (xk : sub x k) : ∃ j, M.mem j U ∧ Seen_d M A j n x := by
    apply ((pick x).mp xt).2.resolve_left
    rintro rfl
    exact KP.mem_irrefl_d kp k (xk k kl)
  have old x (xt : M.mem x T) (xk : sub x k) : ent x k v := by
    obtain_dep ⟨j,hj,xj⟩ := selected x xt xk
    obtain_dep ⟨a,_,u,J,_,r,_⟩ := rows j hj
    exact Markers.single Z mark r.1 xj ▸ (atTop hj r).2.2.2
  have safe x y c (xt : M.mem x T) (yt : M.mem y T) (xy : M.mem x y)
      (yk : sub y k) (label : Seen_d M G y x c) : sub l c := by
    have xk := ((oh.mem lh).mem kl).transitive.memberSubset (yk x xy)
    obtain_dep ⟨j,hj,xj⟩ := selected x xt xk
    obtain_dep ⟨a,ha,ya⟩ := selected y yt yk
    have ja := reflect Z hw po ui mark all hj ha xj ya xy
    obtain_dep ⟨x',_,u,J,_,r,_⟩ := rows j hj
    obtain_dep ⟨y',_,d,K,_,q,_⟩ := rows a ha
    have ex := Markers.single Z mark r.1 xj
    have ey := Markers.single Z mark q.1 ya
    subst x' y'
    obtain_dep ⟨_,b,link,lb⟩ := edge Z mark tr il all hj ha ja r q
    have oldLabel := copy_label (atTop ha q).2.2.1 (fun _ => id) link.2.2.2
    exact same_label Z space fg oldLabel label ▸ lb
  obtain_dep ⟨g,col,big,prices⟩ := column Z po ui mark paths nh il lh rows all
  obtain_dep ⟨u,J,fu,fj,valid,up,keep,raised,new⟩ := raise Z oh fv space fg ok kl lh
    ((pick l).mpr ⟨lh,.inl rfl⟩) old safe col big
  obtain_dep ⟨Y,code⟩ := (pairs).total u J
  refine ⟨Y,(sp n h Y nh).mpr ⟨u,J,B,code,fu,space,fj⟩,⟨l,u,J,il,code,valid⟩,?_⟩
  intro j hj
  obtain_dep ⟨x,b,d,K,_,r,_,ib,xl,_⟩ := rows j hj
  have eq := Markers.single Z mark ib il
  subst b
  have xh := oh.transitive l lh x xl
  obtain_dep ⟨c,_,xc⟩ := col.2.2 x xh
  obtain ⟨xk,up',copy,_⟩ := atTop hj r
  have fd := (state_space Z sp tr nh r).1
  obtain_dep ⟨xj,X,fx,xd⟩ := r
  refine ⟨X,fx,x,l,c,d,K,u,J,xj,il,xl,prices j x c hj xj xc,xd,code,
    rises_trans Z fd fv up' up,?_,raised x xh ((pick x).mpr ⟨xh,.inr ⟨j,hj,xj⟩⟩),g,new,xc⟩
  exact fun y f yx yf => keep y f (fun z hz => xk z (yx z hz)) (copy y f yx yf)

end Pairs

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
