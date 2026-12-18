import Groupwise

/-! Exact unions of blocks and their order modulo finite sets. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Characteristics.Groupwise
open YesMetaZFC.SetTheory.Combinatorics

variable {w k P B X Y f g i j n m a b z s t D F H A L E R Q U V N d γ α β T v x y u c e r h l μ δ C : M.Domain}

section
variable (M : Structure.{u})

/-- Membership in the interval starting at f(i) and ending just
before f(i+1). The universal bound is useful for grouping intervals. -/
set_predicate Block_d / block_m (f i t) in M :=
  ⟪(∃ a, entry_sat_l(i,a,f) ∧ t ∉ a) ∧
    ∀ j b, i ∈ j → entry_sat_l(j,b,f) → t ∈ b⟫

set_predicate Union_d / union_m (w f L Y) in M :=
  ⟪∀ t, t ∈ Y ↔ t ∈ w ∧ ∃ i ∈ L, block_sat_l(f,i,t)⟫

end

theoremₛ interval (hw : M.IsOmega w) (seq : Cone.Listing pairs w X f)
    (ia : Entry_d M i a f) (sj : M.SuccessorOf j i) (jb : Entry_d M j b f) :
    Block_d M f i t ↔ ¬ M.mem t a ∧ M.mem t b := by
  have fn := seq.2.1.1.1
  constructor
  · rintro ⟨⟨c,ic,tc⟩,all⟩
    exact ⟨fn.1.2 i c a ic ia ▸ tc,all j b sj.predecessor_mem jb⟩
  rintro ⟨ta,tb⟩
  refine ⟨⟨a,ia,ta⟩,?_⟩
  intro k c ik kc
  have o := hw.isOrdinal kp
  rcases o.compare_eq_l Z.1 (fn.input_mem_of_pairMember jb) (fn.input_mem_of_pairMember kc)
      with eq | jk | kj
  · subst k
    exact fn.1.2 j b c jb kc ▸ tb
  · exact (o.mem (seq.1.1 c (fn.output_mem_of_pairMember kc))).transitive b
      (seq.2.2 j k b c jk jb kc) t tb
  rcases (sj k).mp kj with ki | eq
  · exact (KP.mem_irrefl_d kp k ((o.mem (fn.input_mem_of_pairMember kc)).transitive i ik k ki)).elim
  exact (KP.mem_irrefl_d kp k ((Z.1.eq_of_same_members k i eq).symm ▸ ik)).elim

theoremₛ block_union (hw : M.IsOmega w) (seq : Cone.Listing pairs w X f)
    (big : InfiniteReal_d M w L) :
    ∃ Y, Union_d M w f L Y ∧ Sp_inf_d pairs w Y ∧ ContainsBlocks_d M w X Y := by
  obtainₛ Y,law := ⟪t ∈ w | ∃ i ∈ L, block_sat_l(f,i,t)⟫
  have fn := seq.2.1.1.1
  have hit : ContainsBlocks_d M w X Y := by
    intro n hn
    obtain_dep ⟨x,hx,nx⟩ := seq.1.2 n hn
    obtain_dep ⟨k,hk,kx⟩ := seq.2.1.2 x hx
    obtain_dep ⟨i,il,ki⟩ := big.2 k hk
    obtain_dep ⟨a,ha,ia⟩ := fn.2.2 i (big.1 i il)
    obtain_dep ⟨j,sj,hj⟩ := hw.1.2 i (big.1 i il)
    obtain_dep ⟨b,hb,jb⟩ := fn.2.2 j hj
    have o := hw.isOrdinal kp
    refine ⟨a,ha,b,hb,(o.mem (seq.1.1 a ha)).transitive x (seq.2.2 k i x a ki kx ia) n nx,
      seq.2.2 i j a b sj.predecessor_mem ia jb,fun t tb ta => ?_⟩
    exact (law t).mpr ⟨o.transitive b (seq.1.1 b hb) t tb,i,il,
      (interval Z hw seq ia sj jb).mpr ⟨ta,tb⟩⟩
  refine ⟨Y,law,(Cone.infinite Z hw).mpr ⟨fun t ht => ((law t).mp ht).1,?_⟩,hit⟩
  intro n hn
  obtain_dep ⟨a,_,b,_,na,ab,into⟩ := hit n hn
  exact ⟨a,into a ab (KP.mem_irrefl_d kp a),na⟩

theoremₛ monotone (hw : M.IsOmega w) (seq : Cone.Listing pairs w X f)
    (big : Sp_inf_d pairs w B) (below : Fe_subset_d pairs w B A)
    (uy : Union_d M w f A Y) (uv : Union_d M w f B V) : Fe_subset_d pairs w V Y := by
  obtain_dep ⟨k,hk,tail⟩ := (fe_subset_tail_l pairs zf hw big.1).mp below
  obtain_dep ⟨a,ha,ka⟩ := seq.2.1.1.1.2.2 k hk
  refine (fe_subset_tail_l pairs zf hw (fun t ht => ((uv t).mp ht).1)).mpr ⟨a,seq.1.1 a ha,?_⟩
  intro t ht ta
  obtain_dep ⟨tw,i,ib,block⟩ := (uv t).mp ht
  exact (uy t).mpr ⟨tw,i,tail i ib (fun ik => ta (block.2 k a ik ka)),block⟩

end Characteristics.Groupwise
end InfinitaryCombinatorics.CountableSupport
