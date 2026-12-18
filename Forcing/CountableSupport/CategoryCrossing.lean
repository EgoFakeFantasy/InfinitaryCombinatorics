import CategoryEnvelope

/-! Crossing a prescribed position inside the model. -/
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
theoremₛ envelope_large (hw : M.IsOmega w) (env : Envelope pairs w f g K)
    (ff : M.IsSetFunctionFromTo pairs f w w) (inc : ∀ k j, Entry_d M k j f → M.mem k j) :
    ∀ i x, Entry_d M i x K → M.mem i x := by
  have ord := hw.isOrdinal kp
  obtainₛ U,mem := ⟪i ∈ w | ∀ x, entry_sat_l(i,x,K) → i ∈ x⟫
  have all : M.MemberSubset w U := by
    apply hw.2
    constructor
    · obtain_dep ⟨o,empty,ho⟩ := hw.1.1
      exact ⟨o,empty,(mem o).mpr ⟨ho,env.init o empty⟩⟩
    intro i hi
    obtain ⟨iw,prev⟩ := (mem i).mp hi
    obtain_dep ⟨m,im,hm⟩ := hw.1.2 i iw
    refine ⟨m,im,(mem m).mpr ⟨hm,fun y my => ?_⟩⟩
    obtain_dep ⟨x,ix⟩ := (env.fn.2.1 i).mp iw
    obtain_dep ⟨j,hj,ij⟩ := ff.2.2 i iw
    have jy := env.step i m x y im ix my i (prev x ix) j (.inl ij)
    have bad (jm : M.mem j m) : False := by
      rcases (im j).mp jm with ji | eq
      · exact KP.mem_irrefl_d kp j ((ord.mem hj).transitive i (inc i j ij) j ji)
      exact KP.mem_irrefl_d kp j ((Z.1.eq_of_same_members j i eq).symm ▸ inc i j ij)
    rcases ord.compare_eq_l Z.1 hm (env.fn.output_mem_of_pairMember my) with eq | lt | gt
    · exact (bad (eq.symm ▸ jy)).elim
    · exact lt
    exact (bad ((ord.mem hm).transitive y gt j jy)).elim
  exact fun i x ix => ((mem i).mp (all i (env.fn.input_mem_of_pairMember ix))).2 x ix

/-- If K(a+1) is still below n, some later trial crosses n.
Internal induction works even when a and n are nonstandard. -/
theoremₛ crossing (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo pairs K w w)
    (large : ∀ i x, Entry_d M i x K → M.mem i x)
    (hn : M.mem n w) (an : M.mem a n)
    (ab : M.SuccessorOf b a) (bx : Entry_d M b x K) (xn : M.mem x n) :
    ∃ i m u v, M.mem a i ∧ M.SuccessorOf m i ∧ Entry_d M i u K ∧ Entry_d M m v K ∧
      ¬ M.mem n u ∧ M.mem n v := by
  have ord := hw.isOrdinal kp
  apply Classical.byContradiction
  intro no
  obtainₛ B,mem := ⟪i ∈ w | a ∈ i → ∀ u, entry_sat_l(i,u,K) → n ∉ u⟫
  have all : M.MemberSubset w B := by
    apply hw.2
    constructor
    · obtain_dep ⟨o,empty,ho⟩ := hw.1.1
      exact ⟨o,empty,(mem o).mpr ⟨ho,fun ao => (empty a ao).elim⟩⟩
    intro i hi
    obtain ⟨iw,prev⟩ := (mem i).mp hi
    obtain_dep ⟨m,im,hm⟩ := hw.1.2 i iw
    refine ⟨m,im,(mem m).mpr ⟨hm,fun am v mv nv => ?_⟩⟩
    rcases (im a).mp am with ai | eq
    · obtain_dep ⟨u,iu⟩ := (fn.2.1 i).mp iw
      exact no ⟨i,m,u,v,ai,im,iu,mv,prev ai u iu,nv⟩
    have same := Z.1.eq_of_same_members a i eq
    subst i
    have e := Z.1.eq_of_same_members m b (fun z => (im z).trans (ab z).symm)
    subst m
    have xv := fn.1.2 b x v bx mv
    subst v
    exact KP.mem_irrefl_d kp n ((ord.mem hn).transitive x xn n nv)
  obtain_dep ⟨v,nv⟩ := (fn.2.1 n).mp hn
  exact ((mem n).mp (all n hn)).2 an v nv (large n v nv)

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
