import RandomBoard
import RandomGame
import RandomColumns
import RandomReaders

/-! A geometric tail bounds every batch at a position. Decisions persist under every jump. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace RandomTree
open RandomCode CantorMass RowQuotient RandomGame YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.Descriptive
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "pow" => M.IsPowerSetOf
local_alias "ent" => Entry_d M
local_alias "aux" => Miller.Poset_d pairs w B R S
local_alias "order" => TreeFactor.TreeOrder_d (M := M) Laver.test w A T S

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate Pays_d / pays_m (P E J z i X) in M using I :=
  ⟪∃ t p h j H v, tag_sat_l(z,t,p,h) ∧ entry_sat_l(i,j,J) ∧ entry_sat_l(j,H,h) ∧
    Bounding.mark_sat_l(H,i,v,p) ∧ letter_sat_l(P,E,i,v,X)⟫

set_predicate Tolls_d / tolls_m (w P E J D k L) in M using I :=
  ⟪∀ z X, entry_sat_l(z,X,L) ↔ z ∈ D ∧ ∃ i ∈ w, i ∉ k ∧ Pays_d(P,E,J,z,i,X)⟫

end

theoremₛ paid (hw : M.IsOmega w) (py : pow P w) (alpha : Alphabet_d pairs w E)
    (sj : M.SuccessorOf j i) (a : Pays_d pairs P E J z i X) :
    Clopen_d M w P X ∧ Tiny_d pairs w j X := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,law⟩ := a
  exact decode Z hw py alpha sj law

/-- Regardless of how many tests have been assigned, at a given
position at most one clopen can be charged to each index. -/
theoremₛ one (part : Partition_d pairs w J) (bank : Stock_d M w A T Q)
    (space : Arena_d pairs w A Q D) (hz : M.mem z D)
    (a : Pays_d pairs P E J z i X) (b : Pays_d pairs P E J z i Y) : X = Y := by
  obtain_dep ⟨t,p,h,j,H,u,c,ij,jh,mu,lx⟩ := a
  obtain_dep ⟨s,q,g,k,K,v,d,ik,kg,mv,ly⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := tag_eq c d
  obtain_dep ⟨hp,_,_,_,_,fn⟩ := data Z space hz c
  have jk := part.1.1.2 i j k ij ik
  subst k
  have same := fn.1.2 j H K jh kg
  subst K
  have dec := (bank H).mp (fn.output_mem_of_pairMember jh)
  have uv := dec.2.2.2 p hp i u v mu mv
  subst v
  exact Z.1.eq_of_same_members X Y fun x => (lx x).trans (ly x).symm

theoremₛ cap (hw : M.IsOmega w) (py : pow P w) (alpha : Alphabet_d pairs w E)
    (part : Partition_d pairs w J) (bank : Stock_d M w A T Q)
    (space : Arena_d pairs w A Q D) (hk : M.mem k w)
    (toll : Tolls_d pairs w P E J D k L) : Cap_d pairs w P k D L := by
  intro z hz I _ all Y un
  obtainₛ V,ps := ⟪𝒫(P)⟫
  obtainₛ W,join := ⟪w ∪ V⟫
  obtainₛ F,_graph,read := ⟪i,X ∈ W | i ∈ w ∧ pays_sat_l(P,E,J,z,i,X)⟫ using pairs
  have law i X : ent i X F ↔ M.mem i w ∧ Pays_d pairs P E J z i X := by
    refine (read i X).trans ⟨fun h => h.2.2,?_⟩
    rintro ⟨hi,a⟩
    obtain_dep ⟨j,s,_⟩ := hw.1.2 i hi
    exact ⟨(join i).mpr (.inl hi),(join X).mpr (.inr ((ps X).mpr
      (paid Z hw py alpha s a).1.1)),hi,a⟩
  have series : Series pairs w P F := by
    refine ⟨fun i X Y _ ix iy => one Z part bank space hz ((law i X).mp ix).2
      ((law i Y).mp iy).2,?_,fun i j X _ sj _ ix =>
        light Z P (paid Z hw py alpha sj ((law i X).mp ix).2).2⟩
    intro i X hi ix
    obtain_dep ⟨j,s,_⟩ := hw.1.2 i hi
    exact open_of_clopen (paid Z hw py alpha s ((law i X).mp ix).2).1
  obtain_dep ⟨U,op,small,tail⟩ := small_tail Z hw py series hk
  intro i _
  obtain_dep ⟨C,e,_⟩ := empty_error Z hw P i
  refine ⟨C,U,e,⟨op,small⟩,?_⟩
  intro x hx _
  obtain_dep ⟨X,hX,mem⟩ := (un x).mp hx
  obtain_dep ⟨_,j,hj,jk,pay⟩ := (toll z X).mp (all X hX)
  exact (tail x).mpr ⟨j,hj,jk,X,(law j X).mpr ⟨hj,pay⟩,mem⟩

theoremₛ marked (trees : Trees M w S A T B) (bank : Stock_d M w A T Q)
    (space : Arena_d pairs w A Q D) (req : Requests_d pairs w S A B T D Q G)
    (game : Board_d M w D G) (toll : Tolls_d pairs w P E J D k L) : Marked_d M w G L := by
  intro z X zx
  obtain_dep ⟨hz,i,hi,ik,t,p,h,j,H,v,c,ij,jh,mark,law⟩ := (toll z X).mp zx
  obtain_dep ⟨hp,_,_,_,_,fh⟩ := data Z space hz c
  have dec := (bank H).mp (fh.output_mem_of_pairMember jh)
  obtain_dep ⟨C,zc⟩ := (game z hz).1
  obtain_dep ⟨_,Y,U,_,_,_,req'⟩ := (req z C).mp zc
  refine ⟨C,zc,?_⟩
  intro f hf n hn y ny
  obtain ⟨_,r,jump⟩ := (req' f).mp hf
  obtain_dep ⟨s,a,b,u,q,g,d,e,hg,_,sub,_⟩ := jump n hn y ny
  obtain ⟨rfl,rfl,rfl⟩ := tag_eq c d
  have hy := r.1 n hn y ny
  have hq := (data Z space hy e).1
  exact (toll y X).mpr ⟨hy,i,hi,ik,u,q,g,j,H,v,e,ij,weaken hg jh,
    dec.2.2.1 p hp q hq ((trees.le q p).mpr ⟨hq,hp,sub.1⟩) i v mark,law⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
