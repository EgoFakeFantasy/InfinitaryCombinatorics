import BinaryTraceGraft

/-! Handle one trace request over a lifted hull. -/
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

/-- A dense set over the suborder can be handled in the hull even if the
set itself is external to that hull. Every graft individually reflects,
and the finite induction runs over the intersection with the hull. -/
theoremₛ handles_hull (hull : Hsub_d pairs w χ I N) (wn : M.mem w N)
    (an : M.mem A N) (pos : ord) (hp : M.mem p A) (pn : M.mem p N) (hn : M.mem n w)
    (dense : ∀ q, M.mem q A → M.mem q N →
      ∃ r, M.mem r A ∧ M.mem r N ∧ Entry_d M r q T ∧ M.mem r D) :
    ∃ q, M.mem q N ∧ Handles_d pairs A n p D q := by
  have hw := hull.1
  obtain_dep ⟨E,cut⟩ := KP.intersection_exists_d kp A N
  obtain_dep ⟨q,qe,keep,all⟩ := handles_in Z hw pos (E := E)
    (fun x h => ((cut x).mp h).1) ((cut p).mpr ⟨hp,pn⟩) hn (D := D) (by
    intro u hu s hs ls
    obtain ⟨ua,un⟩ := (cut u).mp hu
    have h := ((pos.cond u).mp ua).1
    have sn : M.mem s N := by
      have ⟨_,reg,lt,hh,_,_,_,_,_,model,sub,elem⟩ := hull
      obtain_dep ⟨g,hg⟩ := ZF.countable_fseq_l pairs zf hw (ZF.exists_inclusionInjection zf pairs
        ((hw.isOrdinal kp).transitive.memberSubset (two_nat Z hw h.1))) h.2.1
      obtain_dep ⟨f,hf⟩ := ZF.exists_inclusionInjection zf pairs h.2.2.1.1
      exact selem_countable_subset_l pairs model.2 Z hw reg lt hh sub elem wn un
        (ZF.exists_compositionInjection zf pairs hf hg) s hs
    obtain_dep ⟨v,hv,law⟩ := narrow Z hw pos ua hs
    obtain_dep ⟨y,yn,ya,sub,cone⟩ := reflect_cone Z hull an un sn
      ⟨v,hv,fun t ht => ((law t).mp ht).1,fun t ht => ((law t).mp ht).2⟩
    obtain_dep ⟨r,ra,rn,ry,rd⟩ := dense y ya yn
    have subr := ((pos.edge r y).mp ry).2.2
    have sr := contains Z hw ((pos.cond r).mp ra).1 (h.2.2.1.1 s hs)
      (fun t ht => cone t (subr t ht))
    obtain_dep ⟨q,hq,kq,above⟩ := graft Z hw pos ua ra sr ls (Miller.go subr sub)
    have nat := hull_nat Z hull wn
    obtain_dep ⟨v,vn,va,vu,front,cov⟩ := reflect_graft Z hull an (nat _ (two_nat Z hw h.1))
      (nat _ hn) un sn rn (q := q) ⟨hq,kq.1,fun t ht ft => kq.2 t ht (length Z hw hn ft),above⟩
    exact ⟨v,(cut v).mpr ⟨va,vn⟩,⟨vu,fun t ht lt =>
      front t ht (at_length Z hw h.2.1 (h.2.2.1.1 t ht) lt).2⟩,r,(cut r).mpr ⟨ra,rn⟩,rd,cov⟩)
  refine ⟨q,((cut q).mp qe).2,((cut q).mp qe).1,keep,?_⟩
  intro s hs len
  obtain_dep ⟨d,de,dd,cov⟩ := all s hs len
  exact ⟨d,((cut d).mp de).1,dd,cov⟩

end BinaryTree
end InfinitaryCombinatorics.CountableSupport
