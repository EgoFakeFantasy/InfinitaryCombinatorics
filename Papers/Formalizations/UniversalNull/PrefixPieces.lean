import Formalizations.UniversalNull.PrefixReplacement
import Formalizations.UniversalNull.ForestCompletion

/-! A bounded partition into local prefix rules on the keyed space.
Each rule has its own source and target length. No external finiteness
or equal-length restriction is imposed. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

variable (M : Structure.{u}) in
set_predicate Point_d / point_m (f k x l y) in M :=
  ⟪∃ r s, kpair_sat_l(r,k,x) ∧ kpair_sat_l(s,l,y) ∧ entry_sat_l(r,s,f)⟫

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Pieces_d / pieces_m (w P X N f) in M using K₀ :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(f,X,X) ∧
    ∀ k x l y, point_sat_l(f,k,x,l,y) →
      ((k ∉ N ∨ l ∉ N) → Formula.satisfies_extensionalEq_iff_eq(k,l) ∧
        Formula.satisfies_extensionalEq_iff_eq(x,y)) ∧
      (k ∈ N → ∃ i ∈ N, ∃ j ∈ N, replaces_sat_l(w,P,i,x,j,y,x,y) ∧
        ∀ u ∈ P, ∀ v ∈ P, replaces_sat_l(w,P,i,x,j,y,u,v) → point_sat_l(f,k,u,l,v))⟫
end

theoremₛ point_at (prod : M.IsCartesianProduct pairs X w P)
    (pieces : Pieces_d pairs w P X N f) (hk : M.mem k w) (hx : M.mem x P) :
    ∃ l, M.mem l w ∧ ∃ y, M.mem y P ∧ Point_d M f k x l y := by
  obtain_dep ⟨r,rx⟩ := (pairs).total k x
  obtain_dep ⟨s,hs,rs⟩ := pieces.1.1.1.2.2 r ((prod r).mpr ⟨k,hk,x,hx,rx⟩)
  obtain_dep ⟨l,hl,y,hy,sy⟩ := (prod s).mp hs
  exact ⟨l,hl,y,hy,r,s,rx,sy,rs⟩

theoremₛ point_unique (pieces : Pieces_d pairs w P X N f)
    (p : Point_d M f k x l y) (q : Point_d M f k x j v) : l = j ∧ y = v := by
  obtain_dep ⟨r,s,rx,sy,rs⟩ := p
  obtain_dep ⟨t,u,tx,uv,tu⟩ := q
  have eq := (pairs).unique rx tx
  subst t
  have eq' := pieces.1.1.1.1.2 r s u rs tu
  subst u
  exact kpair_injective_l M sy uv

theoremₛ reverse_pieces (pieces : Pieces_d pairs w P X N f) :
    ∃ g, Pieces_d pairs w P X N g ∧ ∀ k x l y, Point_d M g k x l y ↔ Point_d M f l y k x := by
  obtainₛ g,gn,read := ⟪s ∈ X ↦ r ∈ X | entry_sat_l(r,s,f)⟫ using pairs
  case total =>
    intro s hs
    obtain_dep ⟨r,_,rs⟩ := pieces.1.2 s hs
    exact ⟨r,rs⟩
  case unique => exact fun s _ r t => pieces.1.1.2 r t s
  case bound => exact fun _ _ _ rs => pieces.1.1.1.input_mem_of_pairMember rs
  have inv r s : ent s r g ↔ ent r s f :=
    (read s r).trans ⟨And.right,fun rs => ⟨pieces.1.1.1.output_mem_of_pairMember rs,rs⟩⟩
  have back k x l y : Point_d M g k x l y ↔ Point_d M f l y k x :=
    ⟨fun ⟨r,s,rx,sy,rs⟩ => ⟨s,r,sy,rx,(inv s r).mp rs⟩,
     fun ⟨s,r,sy,rx,sr⟩ => ⟨r,s,rx,sy,(inv s r).mpr sr⟩⟩
  refine ⟨g,⟨⟨⟨gn,?_⟩,?_⟩,?_⟩,back⟩
  · exact fun r s t rt st => pieces.1.1.1.1.2 t r s ((inv t r).mp rt) ((inv t s).mp st)
  · intro r hr
    obtain_dep ⟨s,hs,rs⟩ := pieces.1.1.1.2.2 r hr
    exact ⟨s,hs,(inv r s).mpr rs⟩
  intro k x l y xy
  obtain ⟨off,piece⟩ := pieces.2 l y k x ((back k x l y).mp xy)
  refine ⟨fun h => ⟨(off h.symm).1.symm,(off h.symm).2.symm⟩,?_⟩
  intro kn
  have ln : M.mem l N := Classical.byContradiction fun h => h ((off (.inl h)).1.symm ▸ kn)
  obtain_dep ⟨i,hi,j,hj,⟨u,hu,uy,ux⟩,all⟩ := piece ln
  refine ⟨j,hj,i,hi,⟨u,hu,ux,uy⟩,?_⟩
  rintro v hv t ht ⟨a,ha,av,at'⟩
  exact (back k v l t).mpr (all t ht v hv ⟨a,ha,at',av⟩)

theoremₛ depth (hw : M.IsOmega w) (hn : M.mem n w) (hN : M.mem N w) :
    ∃ m, M.mem m w ∧ M.MemberSubset n m ∧ M.MemberSubset N m ∧
      ∀ i, M.mem i N → ∀ j, plus j i n → M.MemberSubset j m := by
  have wo := hw.isOrdinal kp
  obtainₛ f,fn,edge := ⟪i ∈ N ↦ j ∈ w | Formula.satisfies_isOrdinalAddition_iff(j,i,n)⟫ using pairs
  case total =>
    intro i _
    obtain_dep ⟨j,hj,_⟩ := ZF.ordinalAddition_existsUnique zf pairs i (wo.mem hn)
    exact ⟨j,hj⟩
  case unique =>
    intro i _ a b ha hb
    obtain_dep ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique zf pairs i (wo.mem hn)
    exact (uniq a ha).trans (uniq b hb).symm
  case bound =>
    intro i _ hi h
    exact ZF.ordinalAddition_mem_omega zf pairs hw (wo.transitive N hN i hi) hn h
  obtainₛ B,ran := ⟪ranₛ(f)⟫
  have small : Finite_d pairs w B :=
    ⟨N,hN,small_range Z (wo.mem hN) (CantorMass.refl Z N) fn.1 fn.2.1 ran⟩
  have sub b (hb : M.mem b B) := ((ran b).mp hb).elim fun _ e => fn.output_mem_of_pairMember e
  obtain_dep ⟨l,hl,bl⟩ := ZF.finite_nat_bound_l pairs zf hw small sub
  obtain_dep ⟨k,hk,nk,Nk⟩ := join_nat Z hw hn hN
  obtain_dep ⟨m,hm,km,lm⟩ := join_nat Z hw hk hl
  refine ⟨m,hm,fun i h => km i (nk i h),fun i h => km i (Nk i h),?_⟩
  intro i hi j ji
  have jl := bl j ((ran j).mpr ⟨i,(edge i j).mpr ⟨hi,ji⟩⟩)
  exact fun t ht => lm t ((wo.mem hl).transitive j jl t ht)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
