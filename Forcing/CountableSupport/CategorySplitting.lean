import CategoryEquality

/-! Meager exceptional sets for splitting by a fixed fibre. -/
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
variable {o : M.Domain}

section
variable (M : Structure.{u})

set_predicate Fibre_d / fibre_m (w o f X) in M :=
  ⟪∀ i, i ∈ X ↔ i ∈ w ∧ entry_sat_l(i,o,f)⟫

set_predicate ExceptionsFor_d / exceptionsFor_m (w N o Y B) in M :=
  ⟪∀ f, f ∈ B ↔ f ∈ N ∧ ∃ X, Fibre_d(w,o,f,X) ∧ ¬ split_sat_l(w,Y,X)⟫

set_predicate BothDigits_d / bothDigits_m (Y o a i t) in M :=
  ⟪(∃ j ∈ Y, i ∈ j ∧ entry_sat_l(j,o,t)) ∧
    (∃ k ∈ Y, i ∈ k ∧ entry_sat_l(k,a,t))⟫
end

theoremₛ append_in (hw : M.IsOmega w) (words : Fseq_space_d pairs w w S)
    (inf : InfiniteReal_d M w Y) (hs : M.mem s S) (hi : M.mem i w) (ha : M.mem a w) :
    ∃ t, M.mem t S ∧ M.MemberSubset s t ∧
      ∃ j, M.mem j Y ∧ M.mem i j ∧ Entry_d M j a t := by
  obtain_dep ⟨n,hn,fs⟩ := (words s).mp hs
  obtain_dep ⟨b,hb,nb,ib⟩ := above_two Z hw hn hi
  obtain_dep ⟨j,hj,bj⟩ := inf.2 b hb
  have jw := inf.1 j hj
  have tr := ((hw.isOrdinal kp).mem jw).transitive
  obtain_dep ⟨m,sm,hm⟩ := hw.1.2 j jw
  have nj := tr.memberSubset (tr b bj n nb)
  have nm : M.MemberSubset n m := fun x hx => (sm x).mpr (.inl (nj x hx))
  obtain_dep ⟨t,ft,st,law⟩ := pad Z fs nm ha
  exact ⟨t,(words t).mpr ⟨m,hm,ft⟩,st,j,hj,tr b bj i ib,
    law j sm.predecessor_mem (fun h => KP.mem_irrefl_d kp j (nj j h))⟩

/-- For every infinite Y the reals whose zero fibre fails to split
Y form a meager set. The fibre will be used for all rows at once. -/
theoremₛ bad_fibres (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (ho : M.mem o w) (inf : InfiniteReal_d M w Y) :
    ∃ B, Member_d M w S N B ∧ ExceptionsFor_d M w N o Y B := by
  obtainₛ B,bad := ⟪f ∈ N | ∃ X, fibre_sat_l(w,o,f,X) ∧ ¬ split_sat_l(w,Y,X)⟫
  obtain_dep ⟨a,sa,ha⟩ := hw.1.2 o ho
  obtainₛ W,prod := ⟪w × S⟫ using pairs
  obtainₛ R,row := ⟪v ∈ W | ∃ i t, kpair_sat_l(v,i,t) ∧ bothDigits_sat_l(Y,o,a,i,t)⟫
  refine ⟨B,⟨fun f hf => ((bad f).mp hf).1,R,?_,?_⟩,bad⟩
  · intro i hi s hs
    obtain_dep ⟨u,hu,su,j,hj,ij,jo⟩ := append_in Z hw space.1 inf hs hi ho
    obtain_dep ⟨t,ht,ut,rest⟩ := append_in Z hw space.1 inf hu hi ha
    obtain_dep ⟨v,vt⟩ := (pairs).total i t
    exact ⟨t,ht,fun x hx => ut x (su x hx),v,vt,(row v).mpr
      ⟨(prod v).mpr ⟨i,hi,t,ht,vt⟩,i,t,vt,⟨j,hj,ij,entry_le ut jo⟩,rest⟩⟩
  intro f hf meets
  obtain_dep ⟨fn,X,read,no⟩ := (bad f).mp hf
  apply no
  intro i hi
  obtain_dep ⟨t,_,⟨v,vt,hv⟩,tf⟩ := meets i hi
  obtain_dep ⟨_,l,s,vs,⟨j,hj,ij,jo⟩,k,hk,ik,ka⟩ := (row v).mp hv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M vt vs
  refine ⟨⟨j,hj,ij,(read j).mpr ⟨inf.1 j hj,entry_le tf jo⟩⟩,k,hk,ik,fun kx => ?_⟩
  have eq := ((space.2 f).mp fn).1.2 k o a ((read k).mp kx).2 (entry_le tf ka)
  exact KP.mem_irrefl_d kp a (eq ▸ sa.predecessor_mem)

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
