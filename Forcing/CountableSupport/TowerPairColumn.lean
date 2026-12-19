import TowerPairData

/-! Recovering the order of markers and filling the new column. -/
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

theoremₛ ordered (mark : Markers pairs w p A H) (all : grid)
    (hj : M.mem j U) (ha : M.mem a U) (ja : M.mem j a)
    (xj : Seen_d M A j n x) (ya : Seen_d M A a n y) : M.mem x y := by
  obtain_dep ⟨k,b,_,_,_,_,_,_,r,q,kb,_⟩ := all j hj a ha ja
  have eq := Markers.single Z mark r.1 xj
  have eq' := Markers.single Z mark q.1 ya
  subst k b
  exact kb

theoremₛ reflect (hw : M.IsOmega w) (po : ord i) (ui : sub U i) (mark : Markers pairs w p A H) (all : grid)
    (hj : M.mem j U) (ha : M.mem a U)
    (xj : Seen_d M A j n x) (ya : Seen_d M A a n y) (xy : M.mem x y) : M.mem j a := by
  rcases po.compare_eq_l Z.1 (ui j hj) (ui a ha) with eq | lt | gt
  · subst a
    exact (KP.mem_irrefl_d kp y (Markers.single Z mark xj ya ▸ xy)).elim
  · exact lt
  exact (KP.mem_irrefl_d kp y ((((hw.isOrdinal kp).mem (Markers.nat Z mark ya)).transitive x xy y
    (ordered Z mark all ha hj gt ya xj)))).elim

theoremₛ edge (mark : Markers pairs w p A H) (tr : trace i t)
    (il : Seen_d M A i n l) (all : grid) (hj : M.mem j U) (ha : M.mem a U)
    (ja : M.mem j a) (vj : State_d M A F j n k v G) (ua : State_d M A F a n b u J) :
    M.mem k b ∧ ∃ c, Extends_d M k b c v G u J ∧ sub l c := by
  obtain_dep ⟨k',b',v',G',u',J',c,l',r,q,kb,e,il',lc⟩ := all j hj a ha ja
  obtain ⟨rfl,rfl,rfl⟩ := state_unique Z mark tr r vj
  obtain ⟨rfl,rfl,rfl⟩ := state_unique Z mark tr q ua
  have eq := Markers.single Z mark il' il
  subst l'
  exact ⟨kb,c,e,lc⟩

variable (M : Structure.{u}) in
private set_predicate Column_d / column_m (A C e R U i n l x c) in M :=
  ⟪l ⊆ c ∧ ∀ j ∈ U, seen_sat_l(A,j,n,x) → price_sat_l(C,e,R,j,i,n,c)⟫

/-- The new edge labels are prescribed only on the requested markers.
Strict increase there prevents conflicting prescriptions. -/
theoremₛ column (po : ord i) (ui : sub U i) (mark : Markers pairs w p A H)
    (paths : Paths M H R) (nh : ent n h H) (il : Seen_d M A i n l) (lh : M.mem l h)
    (rows : data) (all : grid) :
    ∃ g, func g h h ∧ (∀ x c, ent x c g → sub l c) ∧
      ∀ j x c, M.mem j U → Seen_d M A j n x → ent x c g → Price_d M C e R j i n c := by
  let ρ := ((((((((Definable.nilEnv w).push A).push C).push e).push R).push U).push i).push n).push l
  let φ : BinarySchema 8 := {
    code := closedₛ column_m (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel x c : φ.denote ρ x c ↔ Column_d M A C e R U i n l x c :=
    readₛ column_sat_l M Z.1 ((ρ.push x).push c)
      (.bound 9) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,good⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := h) (Y := h) (by
    intro x _
    by_cases has : ∃ j, M.mem j U ∧ Seen_d M A j n x
    · obtain_dep ⟨j,hj,xj⟩ := has
      obtain_dep ⟨k,b,v,G,c,st,_,bi,_,pc,bc⟩ := rows j hj
      have eq := Markers.single Z mark bi il
      subst b
      have ch : M.mem c h := by
        obtain_dep ⟨_,z,_,_,val⟩ := pc
        obtain_dep ⟨h',nh',ch'⟩ := paths.slot z n c val
        exact mark.width.1.2 n h' h nh' nh ▸ ch'
      refine ⟨c,ch,(rel x c).mpr ⟨bc,?_⟩⟩
      intro a ha xa
      rcases po.compare_eq_l Z.1 (ui j hj) (ui a ha) with eq | lt | gt
      · exact eq ▸ pc
      · exact (KP.mem_irrefl_d kp x (ordered Z mark all hj ha lt xj xa)).elim
      exact (KP.mem_irrefl_d kp x (ordered Z mark all ha hj gt xa xj)).elim
    exact ⟨l,lh,(rel x l).mpr ⟨fun _ => id,fun j hj xj => (has ⟨j,hj,xj⟩).elim⟩⟩)
  exact ⟨g,fg,fun x c xc => ((rel x c).mp (good x c xc)).1,
    fun j x c hj xj xc => ((rel x c).mp (good x c xc)).2 j hj xj⟩

end Pairs

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
