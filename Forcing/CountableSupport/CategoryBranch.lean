import CategoryPrediction

/-! The real determined by an internal play. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

/-- The nested words along the run have total union. The proof needs
only the order invariant, and works for nonstandard finite positions. -/
theoremₛ motion_real (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (plan : Schedule pairs w S J) (trace : M.IsSetFunctionFromTo pairs F w w)
    (inside : ∀ n k, Entry_d M n k F → M.MemberSubset n k)
    (move : ∀ n m k j, M.SuccessorOf m n → Entry_d M n k F → Entry_d M m j F → Move_d M J k j) :
    ∃ x, M.mem x N ∧ ∀ n k r, Entry_d M n k F → Entry_d M k r J → M.MemberSubset r x := by
  obtain_dep ⟨T,fn,comp⟩ := ZF.exists_compositionFunction zf pairs trace plan.1
  have next n m s t (nm : M.SuccessorOf m n) (ns : Entry_d M n s T) (mt : Entry_d M m t T) :
      M.MemberSubset s t := by
    obtain_dep ⟨_,k,nk,ks⟩ := (comp n s).mp ns
    obtain_dep ⟨_,j,mj,jt⟩ := (comp m t).mp mt
    exact ((move n m k j nm nk mj).2 s t ks jt).1
  let ψ : BinarySchema 0 := { code := closedₛ Formula.subset (.bound 1) .newest }
  have le a b : ψ.denote (Definable.nilEnv w) a b ↔ M.MemberSubset a b :=
    readₛ Formula.satisfies_subset_iff (((Definable.nilEnv w).push a).push b) (.bound 1) .newest
  have chain := ZF.rel_chain_l pairs zf ψ (Definable.nilEnv w) hw fn
    (fun a b c _ _ _ h u => (le a c).mpr fun v hv => (le b c).mp u v ((le a b).mp h v hv))
    (fun n m s t nm ns mt => (le s t).mpr (next n m s t nm ns mt))
  obtain_dep ⟨x,fx,law⟩ := join_words Z hw space.1 (fun _ h => h) fn
    (fun n m s t nm ns mt => (le s t).mp (chain n m s t nm ns mt)) (by
      intro n hn
      obtain_dep ⟨m,nm,hm⟩ := hw.1.2 n hn
      obtain_dep ⟨k,hk,nk⟩ := trace.2.2 n hn
      obtain_dep ⟨j,hj,mj⟩ := trace.2.2 m hm
      obtain_dep ⟨s,ks⟩ := (plan.1.2.1 k).mp hk
      obtain_dep ⟨t,ht,jt⟩ := plan.1.2.2 j hj
      obtain_dep ⟨a,ka⟩ := ((move n m k j nm nk mj).2 s t ks jt).2
      obtain_dep ⟨l,hl,ft⟩ := (space.1 t).mp ht
      have kl := ft.input_mem_of_pairMember ka
      have ord := hw.isOrdinal kp
      have nl : M.mem n l := by
        rcases ord.wellOrder.linear.compare n hn k hk with eq | lt | gt
        · exact (Z.1.eq_of_same_members n k eq).symm ▸ kl
        · exact (ord.mem hl).transitive k kl n lt
        exact (KP.mem_irrefl_d kp k (inside n k nk k gt)).elim
      obtain_dep ⟨b,nb⟩ := (ft.2.1 n).mp nl
      exact ⟨b,m,t,(comp m t).mpr ⟨hm,j,mj,jt⟩,nb⟩)
  refine ⟨x,(space.2 x).mpr fx,fun n k r nk kr => ?_⟩
  have nr := (comp n r).mpr ⟨trace.input_mem_of_pairMember nk,k,nk,kr⟩
  obtain_dep ⟨_,_,fr⟩ := (space.1 r).mp (fn.output_mem_of_pairMember nr)
  exact graph_le Z fr (fun i a ia => (law i a).mpr ⟨n,r,nr,ia⟩)

theoremₛ run_real (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (plan : Schedule pairs w S J) (run : Run pairs w J E K g q F) :
    ∃ x, M.mem x N ∧ ∀ n k r, Entry_d M n k F → Entry_d M k r J → M.MemberSubset r x :=
  motion_real Z hw space plan run.fn (fun n k nk => (run.inside n k nk).1) run.move

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
