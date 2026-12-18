import EDCentered

/-! One extension both decides a requested digit and installs a requested promise. The actual digit filling is shared with the original ED factor. -/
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
open Stem

theoremₛ promises (hw : M.IsOmega w) (rows : BaireRows_d pairs w μ D)
    (hm : M.mem m w) (fn : func v m μ) :
    ∃ L, fin w L ∧ (∀ g, M.mem g L → func g w w) ∧
      ∀ i j g, ent i j v → ent j g D → M.mem g L := by
  obtain_dep ⟨X,fd⟩ := rows.1
  obtainₛ f,fg,law :=
    ⟪i ∈ m ↦ g ∈ X | ∃ j, entry_sat_l(i,j,v) ∧ entry_sat_l(j,g,D)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨j,hj,ij⟩ := fn.2.2 i hi
    obtain_dep ⟨g,_,jg⟩ := fd.2.2 j hj
    exact ⟨g,j,ij,jg⟩
  case unique =>
    rintro i _ g h ⟨j,ij,jg⟩ ⟨l,il,lh⟩
    have eq := fn.1.2 i j l ij il
    subst l
    exact fd.1.2 j g h jg lh
  case bound =>
    rintro _ _ _ ⟨_,_,jg⟩
    exact fd.output_mem_of_pairMember jg
  obtainₛ L,rng := ⟪ranₛ(f)⟫
  have fl : func f m L :=
    ⟨fg.1,fg.2.1,fun i hi => (fg.2.2 i hi).imp fun g e => ⟨(rng g).mpr ⟨i,e.2⟩,e.2⟩⟩
  refine ⟨L,ZF.finite_image_l pairs zf hw ⟨m,hm,reflexive_size Z m⟩ fl
    (fun g hg => ((rng g).mp hg).imp fun i e => ⟨fl.input_mem_of_pairMember e,e⟩),?_,
    fun i j g ij jg => (rng g).mpr ⟨i,(law i g).mpr
      ⟨fn.input_mem_of_pairMember ij,j,ij,jg⟩⟩⟩
  intro g hg
  obtain_dep ⟨i,ig⟩ := (rng g).mp hg
  obtain_dep ⟨_,j,_,jg⟩ := (law i g).mp ig
  exact rows.2 j g jg

variable (M : Structure.{u}) in
set_predicate Demand_d / demand_m (i j q) in M :=
  ⟪Uses_d(q,j) ∧ ∃ a, Graph_d(q,i,a)⟫

theoremₛ extend (hw : M.IsOmega w) (ps : Stock_d pairs w μ θ P Y)
    (ed : Ed_d M D P Q) (rows : BaireRows_d pairs w μ D)
    (hi : M.mem i w) (hj : M.mem j μ) (hp : M.mem p P) :
    ∃ q, M.mem q P ∧ ent q p Q ∧ Demand_d M i j q := by
  obtain_dep ⟨s,v,c,m,tag,hs,hc,hm,fn⟩ := unpack Z ps hp
  obtain_dep ⟨L,fl,good,add⟩ := promises Z hw rows hm fn
  obtain_dep ⟨t,a,ht,ia,st,ok⟩ :=
    natural_fill Z hw hi (diff_high Z w) ⟨hs,fl,good⟩
  obtainₛ B,ran := ⟪ranₛ(v)⟫
  have sub : M.MemberSubset B μ :=
    fun y hy => ((ran y).mp hy).elim fun _ h => fn.output_mem_of_pairMember h
  have fb := side Z hw ps hp (U := B) (by
    intro y
    exact ⟨fun h => ⟨sub y h,((ran y).mp h).imp fun _ e => (position_iff tag).mpr e⟩,
      fun h => (ran y).mpr (h.2.imp fun _ e => (position_iff tag).mp e)⟩)
  obtainₛ J,ins := ⟪B ∪ {j}⟫
  obtain_dep ⟨l,u,hl,gu,onto⟩ := enumerate Z hw (ZF.finite_insert_l pairs zf hw fb ins)
    (μ := μ) (fun y hy => ((ins y).mp hy).elim (sub y) (fun eq => eq.symm ▸ hj))
  obtain_dep ⟨q,tq⟩ := Matrix.triple Z t u c
  have hq := pack Z ps tq ht hc hl gu
  have inc {y} (hy : M.mem y J) : Uses_d M q y :=
    ((onto y).mp hy).imp fun _ e => (position_iff tq).mpr e
  refine ⟨q,hq,(ed.2 q p).mpr ⟨hq,hp,?_,?_,?_⟩,inc ((ins j).mpr (.inr rfl)),
    a,(graph_iff tq).mpr ia⟩
  · intro n y bit
    obtain_dep ⟨d,ny,ds⟩ := (graph_iff tag).mp bit
    exact (graph_iff tq).mpr ⟨d,ny,st d ds⟩
  · rintro y ⟨k,ky⟩
    exact inc ((ins y).mpr (.inl ((ran y).mpr ⟨k,(position_iff tag).mp ky⟩)))
  intro n y bit
  have ny := (graph_iff tq).mp bit
  obtain_dep ⟨r,hr,gt⟩ := ht
  have hn := (hw.isOrdinal kp).transitive r hr n (gt.input_mem_of_pairMember ny)
  obtain_dep ⟨d,tg,dt⟩ := ny
  rcases ok d dt with ds | digit
  · exact .inl ((graph_iff tag).mpr ⟨d,tg,ds⟩)
  right
  rintro l g ⟨k,kl⟩ lg gy
  exact (diff_read Z w d g).mp (digit g (add k l g ((position_iff tag).mp kl) lg))
    n hn y y tg gy (fun _ => Iff.rfl)

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
