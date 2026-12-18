import InfinitaryCombinatorics.Forcing.Boolean.ConstantDiagram
import InfinitaryCombinatorics.Forcing.Boolean.IdealSplitting
import MatrixSmallFamily

/-! The ten Cichoń values from one strong coordinate family. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.Values


open BaireCategory

variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M) in
set_predicate CohenChart_d / cohenChart_m (w k c P) in M using I :=
  ⟪∃ S N, diagramValues_sat_l(w,P,c,S,N,k,k,c,c,k,c,k,c,k,c)⟫

namespace Iteration

variable {M : Structure.{1}} (Z : M.Models ZFC) {w k c P : M.Domain}
local_alias "pairs" => pairing Z
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
include Z

/-- The range of the first ω₁ coordinates is already nonmeager. -/
theoremₛ matrix_uniformity {S N U} (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w)
    (sub : M.MemberSubset k c) (wits : CountableSupport.Matrix.Witness_d pairs w c)
    (space : Space_d pairs w S N) (non : Non_d pairs w S N U) : U = k ∨ M.mem U k := by
  obtain_dep ⟨A,size,good,hit⟩ := CountableSupport.Matrix.meeting Z hw wits one sub
  have num := (difference_iff Z hw space U).1.mp non
  rcases KP.ordinal_trichotomy_l kp num.1.1 one.1 with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  obtain_dep ⟨y,fy,bad⟩ := num.2.2 k gt A size good
  obtain_dep ⟨g,hg,yes⟩ := hit y fy
  exact (bad g hg (fun no => (different_iff Z hw g y).mp no yes)).elim

/-- No family of fewer than c functions dominates for eventual
difference. The cardinal comparison here uses no regularity of c. -/
theoremₛ matrix_cover {S N V} (hw : M.IsOmega w) (cc : M.IsCardinal pairs c)
    (wits : CountableSupport.Matrix.Witness_d pairs w c)
    (space : Space_d pairs w S N) (cv : Cov_d pairs w S N V)
    (large : M.mem w V) (le : V = c ∨ M.mem V c) : V = c := by
  rcases le with eq | lt
  · exact eq
  obtain ⟨vc,⟨A,size,good,cover⟩,_⟩ := (difference_iff Z hw space V).2.mp cv
  obtain_dep ⟨g,fg,hit⟩ := CountableSupport.Matrix.beats Z cc wits vc
    (vc.1.transitive.memberSubset large) lt size good
  obtain_dep ⟨y,hy,no⟩ := cover g fg
  exact ((different_iff Z hw g y).mp no (hit y hy)).elim

/-- The two category values determine every vertex by the ZFC arrows. -/
theoremₛ matrix_chart (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs k w)
    (py : M.IsPowerSetOf P w) (cont : M.IsCardinalOf pairs c P)
    (wits : CountableSupport.Matrix.Witness_d pairs w c) : CohenChart_d pairs w k c P := by
  obtain_dep ⟨Q,e,S,N,a,v,n,l,A,V,U,L,b,d,⟨power,count,nulls,cat,bn,dn⟩,
    ⟨ab,av',_,dl,_,_⟩,wa,av,_,_,nl,aa,vu,vn,ll,bu,vd,_,lc⟩ := diagram Z w hw
  have eq := Z.1.eq_of_same_members Q P (fun x => (power x).trans (py x).symm)
  subst Q
  have eq := count.1.eq_of_equinumerous zf pairs cont.1
    (count.2.trans zf pairs (cont.2.symm zf pairs))
  subst e
  have trans {x y z} (hz : M.IsOrdinal z) (xy : x = y ∨ M.mem x y)
      (yz : y = z ∨ M.mem y z) : x = z ∨ M.mem x z := by
    rcases xy with rfl | a
    · exact yz
    rcases yz with rfl | b
    · exact .inr a
    exact .inr (hz.transitive _ b _ a)
  have first := Characteristics.first_successor Z hw one
  have sub : M.MemberSubset k c := by
    rcases first.2.2 c cont.1 (continuum_large Z hw py cont) with e | lt
    · exact fun i hi => e ▸ hi
    exact cont.1.1.transitive.memberSubset lt
  obtain ⟨space,ad,cv,non,cof⟩ := cat
  have uk := matrix_uniformity Z hw one sub wits space non
  have ka := first.2.2 a nulls.1.1 wa
  have ak := equal_between Z one.1 ka (trans one.1 aa
    (trans one.1 ab (trans one.1 bu uk)))
  subst a
  have bk := equal_between Z one.1 (trans bn.1.1 aa ab) (trans one.1 bu uk)
  subst b
  have ak' := equal_between Z one.1 aa ab
  have uk' := equal_between Z one.1 bu uk
  subst A U
  have vk := equal_between Z one.1 av vu
  subst v
  have wc := cont.1.1
  have wv : M.mem w V := av'.elim (fun e => e ▸ wa) (fun h => cv.1.1.transitive _ h _ wa)
  have vc := matrix_cover Z hw cont.1 wits space cv wv (trans wc vn (trans wc nl lc))
  subst V
  have nc := equal_between Z wc vn (trans wc nl lc)
  subst n
  have lc' := equal_between Z wc nl lc
  subst l
  have dc := equal_between Z wc vd (trans wc dl ll)
  subst d
  have lc'' := equal_between Z wc dl ll
  subst L
  exact ⟨S,N,py,cont,nulls,⟨space,ad,cv,non,cof⟩,bn,dn⟩

end Iteration

end InfinitaryCombinatorics.Forcing.Boolean
