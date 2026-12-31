import RandomChoice
import RandomReadback

/-! Pruning yields a single set of viable positions before doing any fusion. -/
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

variable (J : kpair_convention_l.Interpretation M) in
/-- A pool of positions with safe decisions. From any position in the
pool we can meet any dense request of the hull and install one more
test while staying in the pool on infinitely many successors. -/
set_predicate Pool_d / pool_m (w S A B T D Q E F x k N I) in M using J :=
  ⟪∀ z ∈ I, z ∈ D ∧ z ∈ N ∧
    (∀ t p h, tag_sat_l(z,t,p,h) → ∀ j H, entry_sat_l(j,H,h) →
      RandomCode.miss_sat_l(w,E,F,x,k,j,H,p)) ∧
    ∀ Y ∈ N, dense_set_sat_l(A,T,A,Y) → ∀ H ∈ N, H ∈ Q →
      ∀ n ∈ w, ∃ i ∈ w, n ∈ i ∧ ∃ y ∈ I, ∃ U, H ∈ U ∧ jump_sat_l(w,S,A,B,Y,U,z,i,y)⟫

theoremₛ clopens_in (hw : M.IsOmega w) (py : pow P w) :
    OnHulls pairs w (fun N => ∀ X, Clopen_d M w P X → M.mem X N) := by
  obtain_dep ⟨C,b⟩ := book Z w P
  exact ⟨C,fun _ _ _ hull wn cn X h =>
    hull_countable Z hull wn cn (countable_book Z hw py b) X ((b X).mpr h)⟩

theoremₛ survivors (hw : M.IsOmega w) (py : pow P w) (alpha : Alphabet_d pairs w E)
    (part : Partition_d pairs w J) (m : aux) (trees : Trees M w S A T B)
    (bank : Stock_d M w A T Q) (space : Arena_d pairs w A Q D) :
    OnHulls pairs w (fun N => ∀ x, Passes_d pairs w E J N x →
      ∀ F, M.mem F N → M.IsSetFunctionFromTo pairs F w D →
        ∃ k, M.mem k w ∧ ∃ z I, ent k z F ∧ M.mem z I ∧ Pool_d pairs w S A B T D Q E J x k N I) := by
  obtain_dep ⟨G,req,pos⟩ := requests Z w S A B T D Q
  obtain_dep ⟨a,law⟩ := OnHulls.both Z (prune Z hw py alpha part m trees bank space req pos)
    (OnHulls.both Z (clopens_in Z hw py) (ask_in Z hw req))
  refine ⟨a,?_⟩
  intro χ V N hull wn an x pass F fn seq
  obtain ⟨start',cl,ask⟩ := law χ V N hull wn an
  obtain_dep ⟨k,hk,z,b,L,kz,zn,toll,out,moves⟩ := start' x pass F fn seq
  obtainₛ I,cut := ⟪y ∈ D | y ∈ N ∧ RandomGame.outside_sat_l(b,x,y)⟫
  refine ⟨k,hk,z,I,kz,(cut z).mpr ⟨seq.output_mem_of_pairMember kz,zn,out⟩,?_⟩
  intro u hu
  obtain ⟨hd,un,eligible⟩ := (cut u).mp hu
  obtain ⟨safe,next⟩ := moves u hd un eligible
  refine ⟨hd,un,?_,?_⟩
  · intro t p h code j H jh i hi ik ij v mark hit
    obtain_dep ⟨X,letter'⟩ := letter Z P E i v
    obtain_dep ⟨l,sl,_⟩ := hw.1.2 i hi
    exact safe X (cl X (decode Z hw py alpha sl letter').1)
      ((toll u X).mpr ⟨hd,i,hi,ik,t,p,h,j,H,v,code,ij,jh,mark,letter'⟩)
      ((letter' x).mpr ⟨(py x).mpr pass.1,hit⟩)
  intro Y yn dense H hn hq n nω
  obtain_dep ⟨C,U,cn,uc,mem,offer⟩ := ask u Y H hd dense hq un yn hn
  obtain_dep ⟨f,hf,_,go⟩ := next C cn uc
  obtain_dep ⟨i,hi,ni,y,yn',iy,out'⟩ := go n nω
  obtain ⟨_,r,jump⟩ := (offer f).mp hf
  exact ⟨i,hi,ni,y,(cut y).mpr ⟨r.1 i hi y iy,yn',out'⟩,U,mem,jump i hi y iy⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
