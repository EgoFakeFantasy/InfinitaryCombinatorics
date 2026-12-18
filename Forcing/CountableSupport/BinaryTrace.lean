import BinaryTraceFront
import TraceForce

/-! Fusion of projected trace requests for both perfect-tree forcings. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive YesMetaZFC.SetTheory.Internal
open RowQuotient
variable {w A T B S p q r x y t s v u n a i k m f g H D E J X Y L j z P F Q C W K V R G N χ I : M.Domain}
variable {b : Bool}
local_alias "ord" => BinaryTree.Order pairs w B S A T b

/-- The schedule may use sets outside the elementary submodel. We
only assume that the simultaneous solutions to each row are dense over
its conditions. Fusion makes every such row predense below one tree. -/
theoremₛ trace_guide (hull : Hsub_d pairs w χ I N) (wn : M.mem w N)
    (an : M.mem A N) (pos : ord) (hp : M.mem p A) (pn : M.mem p N)
    (dense : ∀ i, M.mem i w → ∀ Q, M.mem Q A → M.mem Q N →
      ∃ R, M.mem R A ∧ M.mem R N ∧ Entry_d M R Q T ∧ Solves_d M H i R) :
    ∃ q, M.mem q A ∧ Guide_d M A T w H p q := by
  have hw := hull.1
  obtainₛ P,pow := ⟪𝒫(A)⟫
  obtainₛ W,fn,edge := ⟪i ∈ w ↦ D ∈ P | ∀ r, r ∈ D ↔ r ∈ A ∧ solves_sat_l(H,i,r)⟫ using pairs
  case total =>
    intro i _
    obtainₛ D,cut := ⟪r ∈ A | solves_sat_l(H,i,r)⟫
    exact ⟨D,cut⟩
  case unique =>
    intro i _ D E one two
    exact Z.1.eq_of_same_members D E (fun r => (one r).trans (two r).symm)
  case bound =>
    intro i D _ test
    exact (pow D).mpr (fun r hr => ((test r).mp hr).1)
  obtain_dep ⟨o,empty,_⟩ := hw.1.1
  obtain_dep ⟨L,h,hit⟩ := run_with_rows Z hw pos hp pn (J := o) (W := W) (by
    intro i hi n u hn ua un
    obtain_dep ⟨D,_,id'⟩ := fn.2.2 i hi
    have law := ((edge i D).mp id').2
    obtain_dep ⟨q,qn,handle⟩ := handles_hull Z hull wn an pos ua un hn (D := D) (by
      intro v va vn
      obtain_dep ⟨r,ra,rn,rv,sol⟩ := dense i hi v va vn
      exact ⟨r,ra,rn,rv,(law r).mpr ⟨ra,sol⟩⟩)
    refine ⟨q,handle.1,qn,handle.2.1,?_,?_⟩
    · exact fun _ task => task.1.elim fun c h => (empty c h.2).elim
    intro E ie
    exact fn.1.2 i D E id' ie ▸ handle)
  obtain_dep ⟨q,f,hq,sub⟩ := fusion Z hw pos h
  refine ⟨q,hq,(pos.edge q p).mpr ⟨hq,hp,sub⟩,?_⟩
  intro i hi Y iy r hr
  obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨n,u,iu⟩ := h.total i hi
  obtain_dep ⟨m,v,jv⟩ := h.total j hj
  obtain_dep ⟨D,_,id'⟩ := fn.2.2 i hi
  have rq := ((pos.edge r q).mp hr.2.2).2.2
  have pr := ((pos.cond r).mp hr.1).1
  obtain_dep ⟨z,hz,_⟩ := pr.2.2.2.1
  obtain_dep ⟨s,hs,ls,_⟩ := through Z hw pr hz (h.valid j m v jv).2.1
  obtain_dep ⟨d,da,dd,cov⟩ := (hit i j n u m v ij iu jv D id').2.2 s (below_all f jv s (rq s hs)) ls
  exact ⟨d,((((edge i D).mp id').2 d).mp dd).2 Y iy,covered Z hw pos hr.1 da hs
    (fun x hx => cov x (below_all f jv x (rq x hx)))⟩

theorem guides (L : BinarySchema 1) (spec : Presents.{u} L) :
    Guides.{u} (TreeFactor.formula L) := by
  intro G z ω χ I N A T S P H sat hull wn an hp pn dense
  obtain_dep ⟨w,B,b,hw,pos⟩ := spec G z
    ((((Definable.nilEnv (M := G) A).push T).push A).push S) sat
  have eq := Structure.IsOmega.eq_l z.1 hw hull.1
  subst w
  exact trace_guide z hull wn an pos hp pn dense

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
