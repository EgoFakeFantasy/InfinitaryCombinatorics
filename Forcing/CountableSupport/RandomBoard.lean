import RandomReplies

/-! Directed requests on tree positions, including non-open dense sets. -/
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

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Requests_d / requests_m (w S A B T D Q G) in M using I :=
  ⟪∀ z C, entry_sat_l(z,C,G) ↔ z ∈ D ∧ ∃ Y U, dense_set_sat_l(A,T,A,Y) ∧
    finite_sat_l(w,U) ∧ U ⊆ Q ∧ offers_sat_l(w,S,A,B,D,Y,U,z,C)⟫

theoremₛ requests (w S A B T D Q : M.Domain) :
    ∃ G, Requests_d pairs w S A B T D Q G ∧
      ∀ u, M.mem u G → ∃ z C, M.mem z D ∧ KPair_d M u z C := by
  obtainₛ W,pr := ⟪w × D⟫ using pairs
  obtainₛ V,pv := ⟪𝒫(W)⟫
  obtainₛ X,px := ⟪𝒫(V)⟫
  obtainₛ L,un := ⟪D ∪ X⟫
  obtainₛ G,graph,read := ⟪z,C ∈ L | z ∈ D ∧ ∃ Y U, dense_set_sat_l(A,T,A,Y) ∧
    finite_sat_l(w,U) ∧ U ⊆ Q ∧ offers_sat_l(w,S,A,B,D,Y,U,z,C)⟫ using pairs
  have req : Requests_d pairs w S A B T D Q G := by
    intro z C
    refine (read z C).trans ⟨fun a => a.2.2,fun a => ⟨(un z).mpr (.inl a.1),?_,a⟩⟩
    obtain_dep ⟨_,Y,U,_,_,_,offers'⟩ := a
    exact (un C).mpr (.inr ((px C).mpr fun f hf => (pv f).mpr
      fun c hc => (pr c).mpr (((offers' f).mp hf).1 c hc)))
  refine ⟨G,req,?_⟩
  intro a h
  obtain_dep ⟨z,C,k⟩ := graph.1 a h
  exact ⟨z,C,((req z C).mp ⟨a,k,h⟩).1,k⟩

include Z in
theorem full (trees : Trees M w S A T B) : Dense_set_d M A T A A :=
  ⟨fun _ hp => ⟨hp,fun e => KP.mem_irrefl_d kp A (e ▸ hp)⟩,
    fun p hp ne => ⟨p,⟨hp,ne,(trees.le p p).mpr ⟨hp,hp,fun _ h => h⟩⟩,hp⟩⟩

theoremₛ board (hw : M.IsOmega w) (m : aux) (trees : Trees M w S A T B)
    (space : Arena_d pairs w A Q D) (req : Requests_d pairs w S A B T D Q G) :
    Board_d M w D G := by
  intro z hz
  refine ⟨?_,?_,?_⟩
  · obtain_dep ⟨o,e,_⟩ := hw.1.1
    obtain_dep ⟨C,a⟩ := offers Z w S A B D A o z
    exact ⟨C,(req z C).mpr ⟨hz,A,o,full Z trees,ZF.finite_empty_l pairs zf hw e,
      fun x h => (e x h).elim,a⟩⟩
  · intro C zc
    obtain_dep ⟨_,Y,U,d,fu,sub,a⟩ := (req z C).mp zc
    exact ⟨nonempty Z hw m trees space hz d fu sub a,fun f hf => ((a f).mp hf).2.1⟩
  intro C F zc zf'
  obtain_dep ⟨_,X,U,dx,fu,uq,a⟩ := (req z C).mp zc
  obtain_dep ⟨_,Y,V,dy,fv,vq,b⟩ := (req z F).mp zf'
  obtain_dep ⟨L,dl,ly,refX⟩ := common_dense Z trees dx dy
  obtainₛ W,un := ⟪U ∪ V⟫
  obtain_dep ⟨K,c⟩ := offers Z w S A B D L W z
  exact ⟨K,(req z K).mpr ⟨hz,L,W,dl,ZF.finite_union_l pairs zf hw fu fv un,
      fun H h => ((un H).mp h).elim (uq H) (vq H),c⟩,
    strengthen Z a c (fun H h => (un H).mpr (.inl h)) refX,
    strengthen Z b c (fun H h => (un H).mpr (.inr h))
      (fun q h => ⟨q,(dl.1 q h).1,ly q h,fun _ e => e⟩)⟩

end RandomTree
end InfinitaryCombinatorics.CountableSupport
