import TowerPairExtension

/-! Fusion of the pair tables and selection from their nested sets of assignments. -/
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

private theoremₛ blank (sp : Space pairs H D) (nh : ent n h H)
    (il : Seen_d M A i n l) (lh : M.mem l h) :
    ∃ Y, Cell_d M D n Y ∧ Start_d M A i n Y := by
  obtainₛ B,space := ⟪h ⟶ h⟫ using pairs
  obtain_dep ⟨v,fv,eval⟩ := ZF.exists_constantFunction zf pairs (source := h) lh
  obtain_dep ⟨G,fg,read⟩ := ZF.exists_constantFunction zf pairs (source := h) ((space v).mpr fv)
  obtain_dep ⟨Y,code⟩ := (pairs).total v G
  have bound x a (xa : ent x a v) : sub a l := by
    have eq := ((eval x a).mp xa).2
    subst a
    exact fun _ => id
  refine ⟨Y,(sp n h Y nh).mpr ⟨v,G,B,code,fv,space,fg⟩,
    l,v,G,il,code,bound,(eval l l).mpr ⟨lh,rfl⟩,?_⟩
  rintro x y a b c _ _ xa _ ⟨g,yg,xc⟩
  have eq := ((read y g).mp yg).2
  subst g
  exact .inl (((eval x c).mp xc).2.symm ▸ bound x a xa)

theoremₛ step (hw : M.IsOmega w) (po : ord p) (mark : Markers pairs w p A H)
    (paths : Paths M H R) (color : Colors pairs p κ C) (down : Down pairs w s p R κ e)
    (cross : Cross pairs w s p A R) (sp : Space pairs H D) :
    Extensible pairs w s p D (Start_d M A) (Join_d M A C e R) := by
  intro i F t hi ht ts tr U ui fu
  have inside := Along.restrict Z hw (Markers.fits Z mark hi) (below Z hw ht.1)
  have rows := items Z hw po mark color down cross hi ht ts tr ui fu
  have links := square Z hw po paths color down cross hi ts tr ui fu
  apply Along.mono Z (Along.both Z hw inside (Along.both Z hw rows links))
  rintro n ⟨⟨h,l,nh,il,lh⟩,r,g⟩
  by_cases ne : ∃ j, M.mem j U
  · obtain_dep ⟨m,hm,last⟩ := ZF.finite_max_l pairs zf hw (po.mem hi) fu ui ne
    exact extend Z hw (po.mem hi) ui mark paths sp tr nh il lh r g hm last
  obtain_dep ⟨Y,cy,ok⟩ := blank Z sp nh il lh
  exact ⟨Y,cy,ok,fun j hj => (ne ⟨j,hj⟩).elim⟩

theoremₛ tables (hw : M.IsOmega w) (pn : PAt_d pairs w p) (closed : Closed pairs w p)
    (hs : inf s) (mark : Markers pairs w p A H) (paths : Paths M H R)
    (color : Colors pairs p κ C) (down : Down pairs w s p R κ e) (cross : Cross pairs w s p A R)
    (spaces : Fibres pairs w D) (sp : Space pairs H D) :
    ∃ t F, inf t ∧ fe t s ∧ Traces pairs w D p F t (Start_d M A) (Join_d M A C e R) := by
  obtain_dep ⟨Q,V,rep⟩ := diagram Z (p := p) (q := Start_d M A) (r := Join_d M A C e R) spaces (by
    intro X
    obtainₛ Q,read := ⟪z ∈ X | ∃ i n x, vertex_sat_l(z,i,n,x) ∧ start_sat_l(A,i,n,x)⟫
    exact ⟨Q,read⟩) (by
    intro Y
    obtainₛ R,read := ⟪b ∈ Y | ∃ u v, kpair_sat_l(b,u,v) ∧ ∃ i j n x y,
      vertex_sat_l(u,i,n,x) ∧ vertex_sat_l(v,j,n,y) ∧ join_sat_l(A,C,e,R,i,j,n,x,y)⟫
    exact ⟨R,read⟩)
  exact fuse Z hw pn closed hs spaces rep (step Z hw pn.1.1 mark paths color down cross sp)

variable (M : Structure.{u}) in
private set_predicate AllowedCode_d / allowedCode_m (A F L t E j k) in M :=
  ⟪∃ n ∈ t, ∃ x, tag_sat_l(L,E,k,n,x) ∧ allow_sat_l(A,F,j,n,x)⟫

/-- Select an assignment that respects every fixed row eventually.
The constraints are nested by restriction to smaller triangles. -/
theoremₛ assignments (hw : M.IsOmega w) (pn : PAt_d pairs w p) (closed : Closed pairs w p)
    (ht : inf t) (mark : Markers pairs w p A H) (sp : Space pairs H D) (tr : trace p t)
    (spaces : Fibres pairs w L)
    (word : ∀ n h d, ent n h H → (Cell_d M L n d ↔ func d h h)) :
    Selects pairs w t L p (Allow_d M A F) := by
  apply chain_select Z hw pn.1.1 closed pn.1.1 (self_card Z p) (p_limit Z hw pn).2.1 spaces ht
  · intro E
    let ρ := (((((Definable.nilEnv w).push A).push F).push L).push t).push E
    let φ : BinarySchema 5 := {
      code := closedₛ allowedCode_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have rel j k : φ.denote ρ j k ↔ AllowedCode_d M A F L t E j k :=
      readₛ allowedCode_sat_l M Z.1 ((ρ.push j).push k)
        (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    obtain_dep ⟨_,_,H,fn,read⟩ := ZF.fiber_function_l pairs zf φ ρ p w
    refine ⟨H,⟨fn.1,fn.2.1⟩,?_⟩
    intro j A ja k
    exact (((read j A).mp ja).2 k).trans (and_congr_right fun _ => rel j k)
  · intro i hi
    apply Along.mono Z (Along.both Z hw (on_set Z hw t) (tr.good i hi))
    rintro n ⟨nt,X,fx,k,v,G,ki,xv,valid⟩
    obtain_dep ⟨h,_,nh⟩ := mark.width.2.2 n (ht.1 n nt)
    have st : State_d M A F i n k v G := ⟨ki,X,fx,xv⟩
    have fv := (state_space Z sp tr nh st).1
    refine ⟨v,(word n h v nh).mpr fv,X,k,v,G,fx,ki,xv,?_,valid.2.2⟩
    exact fun x a b xa xb => fv.1.2 x a b xa xb ▸ (show sub a a from fun _ => id)
  intro i j hj ij
  apply Along.mono Z (Along.both Z hw (on_set Z hw t) (tr.links i j hj ij))
  rintro n ⟨nt,X,Y,fx,fy,k,l,c,v,G,u,J,ki,lj,kl,_,xv,yu,edge⟩ d _
    ⟨Y',l',u',J',fy',lj',yu',low,ok⟩
  have st : State_d M A F i n k v G := ⟨ki,X,fx,xv⟩
  have row : State_d M A F j n l u J := ⟨lj,Y,fy,yu⟩
  obtain ⟨rfl,rfl,rfl⟩ := state_unique Z mark tr row
    (show State_d M A F j n l' u' J' from ⟨lj',Y',fy',yu'⟩)
  obtain_dep ⟨h,_,nh⟩ := mark.width.2.2 n (ht.1 n nt)
  have ol := (hw.isOrdinal kp).mem (Markers.nat Z mark lj)
  exact ⟨X,k,v,G,fx,ki,xv,restrict Z ol (state_space Z sp tr nh st).1
    (state_space Z sp tr nh row).1 kl edge low ok⟩

end Pairs

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
