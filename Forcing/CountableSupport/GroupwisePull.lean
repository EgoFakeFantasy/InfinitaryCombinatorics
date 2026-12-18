import GroupwiseUnion

/-! Pulling groupwise dense families back to block indices. -/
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
variable (I : kpair_convention_l.Interpretation M)
set_predicate Pull_d / pull_m (w f D L) in M using I :=
  ⟪sp_inf_sat_l(w,L) ∧ ∃ Y ∈ D, union_sat_l(w,f,L,Y)⟫
end

/-- If [f(i), f(j)) is contained in V, then every index in
[i,j) belongs to the set of blocks fully contained in V. -/
private theoremₛ regroup (hw : M.IsOmega w) (seq : Cone.Listing pairs w X f)
    (ia : Entry_d M i a f) (jb : Entry_d M j b f)
    (hit : ∀ t, M.mem t b → ¬ M.mem t a → M.mem t V)
    (kj : M.mem k j) (ki : ¬ M.mem k i) (piece : Block_d M f k t) : M.mem t V := by
  obtain_dep ⟨c,kc,tc⟩ := piece.1
  apply hit t (piece.2 j b kj jb)
  intro ta
  have fn := seq.2.1.1.1
  have o := hw.isOrdinal kp
  rcases o.compare_eq_l Z.1 (fn.input_mem_of_pairMember ia)
      (fn.input_mem_of_pairMember kc) with eq | ik | lt
  · subst k
    exact tc (fn.1.2 i a c ia kc ▸ ta)
  · exact tc ((o.mem (seq.1.1 c (fn.output_mem_of_pairMember kc))).transitive a
      (seq.2.2 i k a c ik ia kc) t ta)
  exact ki lt

/-- Any partition of the index set is carried to a coarser
partition of the original tail. Pulling it back gives a union
of entire blocks of the prescribed partition inside D. -/
theoremₛ pull_blocks (hw : M.IsOmega w) (seq : Cone.Listing pairs w X f)
    (dense : Dense_d pairs w D) (inf : Sp_inf_d pairs w B) :
    ∃ L, Pull_d pairs w f D L ∧ ContainsBlocks_d M w B L := by
  obtain_dep ⟨U,_,big,image⟩ := Cone.infinite_image Z hw seq ((Cone.infinite Z hw).mp inf)
  obtain_dep ⟨V,hv,hit⟩ := dense.2.2 U big
  obtainₛ L,mem := ⟪i ∈ w | ∀ t ∈ w, block_sat_l(f,i,t) → t ∈ V⟫
  have ok : ContainsBlocks_d M w B L := by
    intro n hn
    obtain_dep ⟨x,hx,nx⟩ := seq.2.1.1.1.2.2 n hn
    obtain_dep ⟨a,ha,b,hb,xa,ab,get⟩ := hit x (seq.1.1 x hx)
    obtain_dep ⟨i,hi,ia⟩ := (image a).mp ha
    obtain_dep ⟨j,hj,jb⟩ := (image b).mp hb
    refine ⟨i,hi,j,hj,Cone.before Z hw seq nx ia xa,Cone.before Z hw seq ia jb ab,
      fun k kj ki => (mem k).mpr ⟨(hw.isOrdinal kp).transitive j (inf.1 j hj) k kj,?_⟩⟩
    exact fun _ _ piece => regroup Z hw seq ia jb get kj ki piece
  have li : InfiniteReal_d M w L := by
    refine ⟨fun i hi => ((mem i).mp hi).1,fun n hn => ?_⟩
    obtain_dep ⟨i,_,j,_,ni,ij,inc⟩ := ok n hn
    exact ⟨i,inc i ij (KP.mem_irrefl_d kp i),ni⟩
  obtain_dep ⟨Y,law,yi,_⟩ := block_union Z hw seq li
  refine ⟨L,⟨(Cone.infinite Z hw).mpr li,Y,dense.2.1 V hv Y yi
    (downward Z hw yi ?_),law⟩,ok⟩
  intro t ht
  obtain_dep ⟨tw,i,hi,piece⟩ := (law t).mp ht
  exact ((mem i).mp hi).2 t tw piece

theoremₛ pull_dense (hw : M.IsOmega w) (seq : Cone.Listing pairs w X f)
    (dense : Dense_d pairs w D) (read : ∀ L, M.mem L E ↔ Pull_d pairs w f D L) :
    Dense_d pairs w E := by
  refine ⟨fun L hl => ((read L).mp hl).1,?_,?_⟩
  · intro A ha B big below
    obtain_dep ⟨_,Y,hy,uy⟩ := (read A).mp ha
    obtain_dep ⟨V,uv,vi,_⟩ := block_union Z hw seq ((Cone.infinite Z hw).mp big)
    exact (read B).mpr ⟨big,V,dense.2.1 Y hy V vi (monotone Z hw seq big below uy uv),uv⟩
  intro B inf
  obtain_dep ⟨L,hl,hit⟩ := pull_blocks Z hw seq dense inf
  exact ⟨L,(read L).mpr hl,hit⟩

end Characteristics.Groupwise
end InfinitaryCombinatorics.CountableSupport
