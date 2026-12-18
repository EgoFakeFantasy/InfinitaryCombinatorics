import TowerPaths

/-! From coherent tables to the two sides of a cut in finite linear orders. -/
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
set_predicate Endpoint_d / endpoint_m (H A B v i n x) in M :=
  ⟪∃ h a f, entry_sat_l(n,h,H) ∧ seen_sat_l(A,i,n,a) ∧ entry_sat_l(n,f,v) ∧ x ∈ h ∧
    run_sat_l(B,i,a,x,f) ∧ ∀ y ∈ h, run_sat_l(B,i,a,y,f) → y ⊆ x⟫

private theoremₛ unique (mark : Markers pairs w p A H) (fill : Filled pairs w p H A B s v)
    (a : Endpoint_d M H A B v i n x) (b : Endpoint_d M H A B v i n y) : x = y := by
  obtain_dep ⟨h,c,f,nh,ci,nf,xh,run,high⟩ := a
  obtain_dep ⟨l,d,g,nl,di,ng,yl,run',high'⟩ := b
  have e := mark.width.1.2 n l h nl nh
  have e' := Markers.single Z mark di ci
  have e'' := fill.1.1.2 n g f ng nf
  subst l d g
  exact sub_eq Z (high' x xh run) (high y yl run')

/-- Each endpoint is the last column through which its request still
holds, starting at its own marker. The initial segment may be empty. -/
theoremₛ endpoints (hw : M.IsOmega w) (hs : inf s)
    (mark : Markers pairs w p A H) (fill : Filled pairs w p H A B s v) :
    ∃ R, Paths M H R ∧ Cross pairs w s p A R ∧
      ∀ i n x, M.mem i p → Node_d M R i n x → Endpoint_d M H A B v i n x := by
  obtain_dep ⟨R,paths,read⟩ := path_family Z (q := Endpoint_d M H A B v) hw mark.width (by
    intro X
    obtainₛ R,r := ⟪z ∈ X | ∃ i n x, vertex_sat_l(z,i,n,x) ∧ endpoint_sat_l(H,A,B,v,i,n,x)⟫
    exact ⟨R,r⟩) (by
    rintro i n x ⟨h,_,_,nh,_,_,xh,_⟩
    exact ⟨h,nh,xh⟩) (fun _ _ _ _ => unique Z mark fill) p
  refine ⟨R,paths,?_,fun i n x hi => (read i n x hi).mp⟩
  intro i j hi hj
  have fit := Along.restrict Z hw (Markers.fits Z mark hi) (below Z hw hs.1)
  apply Along.mono Z (Along.both Z hw fit (fill.2.2 j i hj hi))
  rintro n ⟨⟨h,b,nh,bi,bh⟩,f,a,c,nf,aj,ci,run⟩
  have eq := Markers.single Z mark ci bi
  subst c
  obtainₛ U,cut := ⟪y ∈ h | run_sat_l(B,j,a,y,f)⟫
  have sub' : sub U h := fun y hy => ((cut y).mp hy).1
  have hw' := mark.width.output_mem_of_pairMember nh
  have oh := (hw.isOrdinal kp).mem hw'
  have fu := ZF.finite_subset_l pairs zf (show fin h from ⟨h,hw',self_card Z h⟩) sub'
  obtain_dep ⟨x,hx,max⟩ := ZF.finite_max_l pairs zf hw oh fu sub' ⟨b,(cut b).mpr ⟨bh,run⟩⟩
  have high y (yh : M.mem y h) (good : Run_d M B j a y f) : sub y x := by
    rcases max y ((cut y).mpr ⟨yh,good⟩) with lt | rfl
    · exact (oh.mem (sub' x hx)).transitive.memberSubset lt
    exact fun _ => id
  exact ⟨b,x,bi,(read j n x hj).mpr
    ⟨h,a,f,nh,aj,nf,sub' x hx,((cut x).mp hx).2,high⟩,high b bh run⟩

variable (M : Structure.{u}) in
private set_predicate Evaluate_d / evaluate_m (v d n x) in M :=
  ⟪∀ f k y, entry_sat_l(n,f,v) → entry_sat_l(n,k,d) → entry_sat_l(k,y,f) → y = x⟫

/-- Evaluate an interpolating column. At irrelevant coordinates there
may be no column or no table; the default value is never used on a
tail witnessing one of the requests. -/
theoremₛ evaluate (hw : M.IsOmega w) (mark : Markers pairs w p A H)
    (fill : Filled pairs w p H A B s v)
    (read : ∀ i n x, M.mem i p → Node_d M R i n x → Endpoint_d M H A B v i n x)
    (gap : Interpolates pairs w s p A R) :
    ∃ t g, inf t ∧ func g t w ∧ ∀ i, M.mem i p →
      along t (fun n => ∃ y, ent n y g ∧ Request_d M B i y) := by
  obtain_dep ⟨t,d,ht,_,fd,positions,left,right⟩ := gap
  let ρ := ((Definable.nilEnv w).push v).push d
  let φ : BinarySchema 2 := {
    code := closedₛ evaluate_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n x : φ.denote ρ n x ↔ Evaluate_d M v d n x :=
    readₛ evaluate_sat_l M Z.1 ((ρ.push n).push x)
      (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,ev⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := t) (Y := w) (by
    intro n hn
    by_cases defn : ∃ f k y, ent n f v ∧ ent n k d ∧ ent k y f
    · obtain_dep ⟨f,k,y,nf,nk,ky⟩ := defn
      obtain_dep ⟨h,_,nh⟩ := mark.width.2.2 n (ht.1 n hn)
      have ff := fill.2.1 n h f nh nf
      refine ⟨y,(hw.isOrdinal kp).transitive n (ht.1 n hn) y (ff.output_mem_of_pairMember ky),
        (rel n y).mpr ?_⟩
      intro u l z nu nl lz
      have eq := fill.1.1.2 n u f nu nf
      have eq' := fd.2 n l k nl nk
      subst u l
      exact fun i => (ff.1.2 k z y lz ky) ▸ Iff.rfl
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    exact ⟨o,ho,(rel n o).mpr fun f k y a b c => (defn ⟨f,k,y,a,b,c⟩).elim⟩)
  refine ⟨t,g,ht,fg,?_⟩
  intro i hi
  apply Along.mono Z (Along.both Z hw (on_set Z hw t) (Along.both Z hw (left i hi) (right i hi)))
  rintro n ⟨hn,⟨a,k,ai,nk,ak⟩,l,b,nl,bi,lb⟩
  obtain_dep ⟨h,c,f,nh,ci,nf,bh,run,_⟩ := read i n b hi bi
  have eq := fd.2 n l k nl nk
  have eq' := Markers.single Z mark ci ai
  subst l c
  have oh := (hw.isOrdinal kp).mem (mark.width.output_mem_of_pairMember nh)
  have hk0 := positions n k nk
  have kh := le_lt Z ((hw.isOrdinal kp).mem hk0) oh lb bh
  obtain_dep ⟨y,_,ky⟩ := (fill.2.1 n h f nh nf).2.2 k kh
  obtain_dep ⟨x,_,nx⟩ := fg.2.2 n hn
  exact ⟨x,nx,(Z.1.eq_of_same_members y x ((rel n x).mp (ev n x nx) f k y nf nk ky)) ▸ run k y ak lb ky⟩

end Tables

end Characteristics.Towers
end InfinitaryCombinatorics.CountableSupport
