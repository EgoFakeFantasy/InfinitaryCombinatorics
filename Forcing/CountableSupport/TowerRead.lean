import TowerTableStep

/-! Selecting a simultaneous continuation of the coherent prefixes. -/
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

namespace Tables
variable (M : Structure.{u}) in
private set_predicate Continue_d / continue_m (A F i n v) in M :=
  ⟪∃ f a, seen_sat_l(F,i,n,f) ∧ seen_sat_l(A,i,n,a) ∧ copy_sat_l(a,f,v)⟫

variable (M : Structure.{u}) in
private set_predicate ContinueCode_d / continueCode_m (A F D s E j k) in M :=
  ⟪∃ n ∈ s, ∃ x, tag_sat_l(D,E,k,n,x) ∧ continue_sat_l(A,F,j,n,x)⟫

private theoremₛ continuation (hw : M.IsOmega w) (pn : PAt_d pairs w p)
    (closed : Closed pairs w p) (spaces : Fibres pairs w D) (hs : inf s)
    (mark : Markers pairs w p A H)
    (tr : Traces pairs w D p F s (Start_d M A B) (Join_d M A B)) :
    Selects pairs w s D p (Continue_d M A F) := by
  apply chain_select Z hw pn.1.1 closed pn.1.1 (self_card Z p) (p_limit Z hw pn).2.1 spaces hs
  · intro E
    let ρ := (((((Definable.nilEnv w).push A).push F).push D).push s).push E
    let φ : BinarySchema 5 := {
      code := closedₛ continueCode_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have rel j k : φ.denote ρ j k ↔ ContinueCode_d M A F D s E j k :=
      readₛ continueCode_sat_l M Z.1 ((ρ.push j).push k)
        (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
    obtain_dep ⟨_,_,H,fn,read⟩ := ZF.fiber_function_l pairs zf φ ρ p w
    refine ⟨H,⟨fn.1,fn.2.1⟩,?_⟩
    intro j A ja k
    exact (((read j A).mp ja).2 k).trans (and_congr_right fun _ => rel j k)
  · intro i hi
    apply Along.mono Z (tr.good i hi)
    rintro n ⟨f,v,a,_,u,_⟩
    exact ⟨f,tr.cells i n f v,f,a,v,u,fun _ _ _ => id⟩
  intro i j hj ij
  apply Along.mono Z (tr.links i j hj ij)
  rintro n ⟨f,g,v,u,a,b,ai,bj,ab,same,_⟩ x _ ⟨h,c,r,q,copy⟩
  have eq := Traces.single Z tr r u
  have eq' := Markers.single Z mark q bj
  subst h c
  exact ⟨f,a,v,ai,fun k y ka ky =>
    copy k y (fun z hz => ab z (ka z hz)) (same k y ka ky)⟩

def Filled (I : kpair_convention_l.Interpretation M) (w p H A B s v : M.Domain) : Prop :=
  (M.IsSetFunction I v ∧ M.IsDomainOf I s v) ∧
    (∀ n h f, Entry_d M n h H → Entry_d M n f v → M.IsSetFunctionFromTo I f h n) ∧
    ∀ i j, M.mem i p → M.mem j p → Along I w s (fun n =>
      ∃ f a b, Entry_d M n f v ∧ Seen_d M A i n a ∧ Seen_d M A j n b ∧ Run_d M B i a b f)

theoremₛ fill (hw : M.IsOmega w) (pn : PAt_d pairs w p) (closed : Closed pairs w p)
    (mark : Markers pairs w p A H) (ok : Compatible pairs w p B) :
    ∃ t v, inf t ∧ Filled pairs w p H A B t v := by
  obtain_dep ⟨D,spaces,sp⟩ := space Z hw mark.width
  obtain_dep ⟨s,F,hs,tr⟩ := tables Z hw pn closed mark spaces sp ok
  obtain_dep ⟨t,v,ht,ts,fv,cells,all⟩ := continuation Z hw pn closed spaces hs mark tr
  have tv n h f (nh : ent n h H) (nf : ent n f v) := (sp n h f nh).mp (cells n f nf)
  refine ⟨t,v,ht,fv,tv,?_⟩
  intro i j hi hj
  by_cases lt : M.mem j i
  · apply Along.mono Z (Along.both Z hw (on_set Z hw t)
      (Along.restrict Z hw (Markers.ordered Z mark hj hi lt) (below Z hw ht.1)))
    rintro n ⟨hn,b,a,bj,ai,ba⟩
    obtain_dep ⟨f,nf⟩ := (fv.2 n).mp hn
    exact ⟨f,a,b,nf,ai,bj,fun k _ ak kb _ => (KP.mem_irrefl_d kp b (kb b (ak b ba))).elim⟩
  have join : along s (fun n => ∃ f g, Seen_d M F i n f ∧ Seen_d M F j n g ∧ Join_d M A B i j n f g) := by
    rcases pn.1.1.compare_eq_l Z.1 hi hj with eq | ij | ji
    · subst j
      apply Along.mono Z (Along.both Z hw (on_set Z hw s) (tr.good i hi))
      rintro n ⟨hn,f,nf,start⟩
      obtain_dep ⟨h,_,nh⟩ := mark.width.2.2 n (hs.1 n hn)
      exact ⟨f,f,nf,nf,self Z ((sp n h f nh).mp (tr.cells i n f nf)).1 start⟩
    · exact tr.links i j hj ij
    exact (lt ji).elim
  apply Along.mono Z (Along.both Z hw (Along.restrict Z hw join (below Z hw ts)) (all j hj))
  rintro n ⟨⟨_,g,_,ng,a,b,ai,bj,_,_,run⟩,f,nf,u,c,nu,cj,copy⟩
  have eq := Traces.single Z tr nu ng
  have eq' := Markers.single Z mark cj bj
  subst u c
  obtain_dep ⟨h,_,nh⟩ := mark.width.2.2 n (ht.1 n ((fv.2 n).mpr ⟨f,nf⟩))
  have ff := tv n h f nh nf
  have fg := (sp n h g nh).mp (tr.cells j n g ng)
  refine ⟨f,a,b,nf,ai,bj,?_⟩
  intro k x ak kb kx
  obtain_dep ⟨y,_,ky⟩ := fg.2.2 k (ff.input_mem_of_pairMember kx)
  exact ff.1.2 k y x (copy k y kb ky) kx ▸ run k y ak kb ky

end Tables

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
