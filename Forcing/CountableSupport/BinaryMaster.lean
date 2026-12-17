import BinaryFusion

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace BinaryTree
open YesMetaZFC.SetTheory.Descriptive
variable {ω B S A T p q r s t x y u v a n m k i j : M.Domain}
local_alias "sp" => Fseq_space_d pairs ω B S
local_alias "perf" => Perfect_d pairs ω B S

open Miller
variable {b : Bool}
local_alias "ord" => Order pairs ω B S A T b

variable {X H J N L K : M.Domain}
local_alias "seq" => Run pairs ω B A T J N H p

variable {D : M.Domain}

/-- Each dense set in N admits a single internally finite set of
witnesses in N, predense below the fusion. -/
theoremₛ finite_master (hw : M.IsOmega ω) (pos : ord) (ready : Ready pairs ω S A N)
    (count : M.CardinalLessOrEqual pairs N ω) (hp : M.mem p A) (pn : M.mem p N) :
    ∃ q, Below_d M A T A q p ∧ ∀ D, M.mem D N → Dense_set_d M A T A D →
      ∃ Y, Finite_d pairs ω Y ∧ M.MemberSubset Y D ∧ M.MemberSubset Y N ∧
        ∀ r, Below_d M A T A r q → ∃ d, M.mem d Y ∧ Cmp_d M A T A r d := by
  obtain_dep ⟨J,inj⟩ := count
  obtain_dep ⟨H,h⟩ := run Z hw pos hp pn (J := J)
    (fun i _ _ _ hn ha hin => respond Z hw pos ready inj ha hin hn i)
  obtain_dep ⟨q,f,hq,sub⟩ := fusion Z hw pos h
  refine ⟨q,⟨hq,fun e => KP.mem_irrefl_d kp A (e ▸ hq),(pos.edge q p).mpr ⟨hq,hp,sub⟩⟩,?_⟩
  intro D dn dense
  obtain_dep ⟨i,hi,di⟩ := inj.1.2.2 D dn
  obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
  obtain_dep ⟨n,u,iu⟩ := h.total i hi
  obtain_dep ⟨m,v,jv⟩ := h.total j hj
  obtain ⟨_,hm,_,vn⟩ := h.valid j m v jv
  have hit := ((h.step i j n u m v ij iu jv).2.2 D ⟨di,dense⟩).2.2
  obtainₛ L,law := ⟪s ∈ q | Formula.satisfies_isSequenceOfLength_iff(s,m)⟫ using pairs
  have pq := ((pos.cond q).mp hq).1
  have fin := finite_level Z hw pq.2.1 pq.1 hm (L := L) fun s hs =>
    ⟨pq.2.2.1.1 s ((law s).mp hs).1,((law s).mp hs).2⟩
  let η := (((Definable.nilEnv A).push A).push v).push D
  let φ : BinarySchema 3 := {
    code := closedₛ Laver.covers_m (.bound 4) (.bound 1) (.bound 3) (.bound 2) .newest }
  have read s d : φ.denote η s d ↔ Laver.Covers_d M A s v D d :=
    readₛ Laver.covers_sat_l M ((η.push s).push d)
      (.bound 4) (.bound 1) (.bound 3) (.bound 2) .newest
  obtain_dep ⟨F,fn,labels⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := L) (Y := N) (by
    intro s hs
    obtain ⟨sq,ls⟩ := (law s).mp hs
    obtain_dep ⟨d,hd,c⟩ := ready.witness s v D (pq.2.2.1.1 s sq) vn dn
      (hit s (below_all f jv s sq) ls)
    exact ⟨d,hd,(read s d).mpr c⟩)
  obtain_dep ⟨Y,ran⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  have small : Finite_d pairs ω Y := by
    have map : M.IsSetFunctionFromTo pairs F L Y := by
      refine ⟨fn.1,fn.2.1,?_⟩
      intro s hs
      obtain_dep ⟨d,_,sd⟩ := fn.2.2 s hs
      exact ⟨d,(ran d).mpr ⟨s,sd⟩,sd⟩
    apply ZF.finite_image_l pairs zf hw fin map
    intro d hd
    obtain_dep ⟨s,sd⟩ := (ran d).mp hd
    exact ⟨s,fn.input_mem_of_pairMember sd,sd⟩
  refine ⟨Y,small,?_,?_,?_⟩
  · intro d hd
    obtain_dep ⟨s,sd⟩ := (ran d).mp hd
    exact ((read s d).mp (labels s d sd)).2.1
  · intro d hd
    obtain_dep ⟨_,sd⟩ := (ran d).mp hd
    exact fn.output_mem_of_pairMember sd
  intro r hr
  have pr := ((pos.cond r).mp hr.1).1
  have rq := ((pos.edge r q).mp hr.2.2).2.2
  obtain_dep ⟨o,ho,_⟩ := pr.2.2.2.1
  obtain_dep ⟨s,hs,ls,_⟩ := through Z hw pr ho hm
  obtain_dep ⟨d,_,sd⟩ := fn.2.2 s ((law s).mpr ⟨rq s hs,ls⟩)
  obtain ⟨da,_,all⟩ := (read s d).mp (labels s d sd)
  exact ⟨d,(ran d).mpr ⟨s,sd⟩,covered Z hw pos hr.1 da hs
    (fun x hx => all x (below_all f jv x (rq x hx)))⟩

theoremₛ proper (hw : M.IsOmega ω) (pos : ord) : Proper_d pairs ω A T A := by
  intro X inc
  obtain_dep ⟨C,hc,closed⟩ := club Z hw pos inc
  refine ⟨C,hc,?_⟩
  intro N hn p pn hp _
  obtain_dep ⟨q,hq,meet⟩ := finite_master Z hw pos (closed N hn) (hc.members N hn).2 hp pn
  refine ⟨q,hq,hq.1,hq.2.1,?_⟩
  intro D dn dense r hr
  obtain_dep ⟨Y,_,yd,yn,hit⟩ := meet D dn dense
  obtain_dep ⟨d,hd,cmp⟩ := hit r hr
  exact ⟨d,yd d hd,yn d hd,cmp⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
