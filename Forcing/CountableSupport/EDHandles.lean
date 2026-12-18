import EDLarge

/-! An extension of the selected limit is compatible with almost all terms for the specified ultrafilter, simultaneously for every guardrail. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
local_alias "key" => Matrix.Triple_d M
local_alias "word" => Stem.Sequence pairs
theoremₛ handles (hw : M.IsOmega w) (ps : Stock_d pairs w μ θ P Y)
    (paint : Paint_d pairs μ P Y A) (reads : Reads_d M R W)
    (filters : Available_d pairs w H F)
    (closed' : Closed_d pairs w μ R F S D) (ed : Ed_d M D P Q) :
    Handles_d pairs w P Q Y A H W F := by
  refine ⟨fun y _ => amalgamate Z hw ps paint ed y,?_⟩
  intro h hh U hu y _ f _ mono z hz zy resp x hx xz
  have uf := filters.2 h hh U hu
  obtain_dep ⟨s,v,c,m,tag,gv,yt⟩ := paint.2 z y zy
  obtain_dep ⟨_,_,_,_,code,_,_,hl,gl⟩ := unpack Z ps hz
  obtain ⟨rfl,rfl,rfl⟩ := Matrix.triple_unique tag code
  have hm : M.mem m w := length_unique Z gl gv ▸ hl
  obtain_dep ⟨r,_,_,_,tx,stem,_⟩ := unpack Z ps hx
  have below := ((ed.2 x z).mp xz).2.2
  have fit : Accepts M D z r :=
    ⟨fun n a g => (graph_iff tx).mp (below.1 n a g),
      fun n a na => below.2.2 n a ((graph_iff tx).mpr na)⟩
  obtain_dep ⟨B,hb,large'⟩ := large_set Z hw closed' hu ⟨uf.1,uf.2⟩
    (reads h f z resp) tag hm gv stem fit
  refine ⟨B,hb,?_⟩
  intro k hk p hp pk
  obtain_dep ⟨_,pt,fn⟩ := recover Z paint (mono k p pk) yt
  refine join Z hw ps ed hx hp tx ⟨fun n a g =>
    fit.1 n a ((graph_iff tag).mpr ((graph_iff pt).mp g)),?_⟩
  intro n a na
  by_cases old : ent n a s
  · exact .inl ((graph_iff pt).mpr old)
  right
  rintro j g ⟨i,ij⟩
  exact large' k hk p pk n a na old i
    (fn.input_mem_of_pairMember ((position_iff pt).mp ij)) j g ij

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
