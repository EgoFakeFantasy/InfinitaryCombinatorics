import Formalizations.CHBracket.ProgramDiagonal

/-!
# Full internal elementarity of the diagonal map

The constant samples reduce Łoś's theorem to equality of satisfaction
for every code in the internal set of formulas. This is the elementary
map predicate used in the large cardinal sentence.

Haoxuan Ye
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Programs
open YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport (pairing)
variable {S : Structure.{1}} {κ U D J w A B R F E H T L K I₀ G Q Z₀ N a b c d e g h i j k m n p q r t x y z : S.Domain}

theorem membership_code (Z : S.Models ZFC) (ne : ∃ x, S.mem x U) :
    ∃ c R, Smem_d (pairing Z) c U R := by
  have z := ZFC.models_zf_l Z
  have k := ZF.modelsKP z
  obtain ⟨B,b⟩ := KP.kprod_exists_l k U U
  obtainₛ R, h := ⟪p ∈ B | ∃ x y, kpair0_sat_l(p,x,y) ∧ x ∈ y⟫
  obtain ⟨u,t⟩ := cut_table k (A := U) (B := U) (P := B) b h
  obtain ⟨c,d⟩ := (pairing Z).total U R
  refine ⟨c,R,⟨d,ne,?_,fun x y l => ⟨((t x y).mp l).1,((t x y).mp l).2.1⟩⟩,t⟩
  intro p m
  obtain ⟨x,_,y,_,v⟩ := u _ m
  exact ⟨x,y,v⟩

variable {W : Frame (S := S) κ} {P : Index W} (V : Power P)
local notation "I" => pairing W.zfc
local notation "Graph" => CodedMap (S := S) (A := W.U) (B := V.U) V.j

theorem diagonal_row (graph : Graph J) (cmp : Comparison V w R E F n T K)
    (hr : S.mem r n) (hf : S.mem f E) (hg : S.mem g K)
    (fg : Smap_assign_d I w J f g) :
    Ssat_d I W.U R E F n r f ↔ Ssat_d I V.U T K F n r g := by
  obtain ⟨A,a,t,d⟩ := diagonal_tuple V graph ((cmp.src.space _).mp hf) fg
  refine Iff.trans ?_ (cmp.los hr _ a _ hg t).symm
  constructor
  · exact fun h => P.all fun _ l => (truth_at P cmp.src.space a hf (d _ l)).mpr h
  intro h
  obtain ⟨x,m,e⟩ := P.point (p := Truth_d I w W.U R E F n A r) h
  exact (truth_at P cmp.src.space a hf (d x m)).mp e

theorem elementary (graph : Graph J) (hw : S.IsOmega w)
    (src : Smem_d I c W.U R) (tgt : Smem_d I d V.U T) :
    Smap_d I w c d W.U V.U J := by
  obtain ⟨C,code⟩ := scode_exists_l I W.zf hw
  obtain ⟨E,e⟩ := ZF.exists_functionSpace W.zf I w W.U
  obtain ⟨K,k⟩ := ZF.exists_functionSpace W.zf I w V.U
  refine ⟨injective V graph,C,code,fun a f g ha hf hg h => ?_⟩
  obtain ⟨n,F,r,u⟩ := (code _).mp ha
  have cmp : Comparison V w R E F n T K := ⟨⟨u.2.1,⟨c,src⟩,e⟩,⟨d,tgt⟩,k⟩
  exact (satisfies_decode_l I W.zfc.1 src.1 u e).trans
    ((diagonal_row V graph cmp u.2.2 ((e f).mpr hf) ((k g).mpr hg) h).trans
      (satisfies_decode_l I W.zfc.1 tgt.1 u k).symm)

end Programs
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
