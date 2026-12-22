import Formalizations.UniversalNull.PrefixUniform

/-! A simultaneous lower bound in the forest algebra, and a single
depth for all tuples in a box. No member of the ground-model action
has to be chosen after a forcing extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate UniformForest_d / uniformForest_m () bound in M using K₀ :=
  ⟪∀ w P X T R b D V A S z F G r, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isPowerSet_iff(P,w) → system_sat_l(w,P,X,T,R,b,D,V) →
    cond_order_sat_l(D,V,D) → regular_sat_l(D,V,A,S,z) →
    family_sat_l(w,P,X,F) → acts_sat_l(w,P,D,V,A,S,F,G,r) →
    ∀ q ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(q,z) →
      ∃ W ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(W,z) ∧ entry_sat_l(W,q,S) ∧
      ∃ n ∈ w, ∀ L ∈ w, ∀ j ∈ w, n ⊆ j → ∀ Y, selected_sat_l(P,L,j,Y) → ∀ d ∈ w,
      ∃ s ∈ w, d ∈ s ∧ ∃ m ∈ w, Formula.satisfies_isOrdinalAddition_iff(m,j,s) ∧ j ∈ m ∧
      ∃ C, finite_sat_l(w,C) ∧ sources_sat_l(L,j,m,Y,C) ∧ remainder_sat_l(w,P,L,j,m,Y,C) ∧
      ∃ I, ∃ a ∈ w, j ⊆ a ∧ Formula.satisfies_isInjectionFromTo_iff(I,C,P) ∧
        (∀ E, near_sat_l(P,C,I,a,E) → targets_sat_l(P,j,C,E)) ∧
        uniform_sat_l(w,P,A,S,F,G,r,q,C,I,a,W)⟫

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate UniformRun_d / uniformRun_m (w P A S F G r q W n) in M using K₀ :=
  ⟪∀ L ∈ w, ∀ j ∈ w, n ⊆ j → ∀ Y, selected_sat_l(P,L,j,Y) → ∀ d ∈ w,
      ∃ s ∈ w, d ∈ s ∧ ∃ m ∈ w, Formula.satisfies_isOrdinalAddition_iff(m,j,s) ∧ j ∈ m ∧
      ∃ C, finite_sat_l(w,C) ∧ sources_sat_l(L,j,m,Y,C) ∧ remainder_sat_l(w,P,L,j,m,Y,C) ∧
      ∃ I, ∃ a ∈ w, j ⊆ a ∧ Formula.satisfies_isInjectionFromTo_iff(I,C,P) ∧
        (∀ E, near_sat_l(P,C,I,a,E) → targets_sat_l(P,j,C,E)) ∧
        uniform_sat_l(w,P,A,S,F,G,r,q,C,I,a,W)⟫

theoremₛ run_of_stable (hw : M.IsOmega w) (power : pow P w)
    (cart : M.IsCartesianProduct pairs X w P)
    (fam : Family_d pairs w P X F) (act : M.IsSetFunctionFromTo pairs r F G)
    (fixed : ∀ f h, ent f h r →
      (∀ k x l y, Point_d M f k x l y → k = l ∧ CantorMass.Agree_d M n x y) →
      ∃ U, M.mem U A ∧ ent q U h ∧ ent W U S) :
    UniformRun_d pairs w P A S F G r q W n := by
  intro L hL j hj nj Y sel d hd
  obtain_dep ⟨s,hs,ds,m,hm,sum,lt⟩ := precision Z hw hj hd
  have jm := ((hw.isOrdinal kp).mem hm).transitive.memberSubset lt
  obtain_dep ⟨C,fin,src⟩ := sources Z hw hL hm j Y
  obtain_dep ⟨N,hN,lay⟩ := layout Z hw hL hm jm src P
  obtain_dep ⟨I,t,ht,inj,box⟩ := target_box Z hw power hm jm (n := j) (fun _ h => h) fin src
  obtain_dep ⟨a,ha,ja,boxes,all⟩ := uniform_of_stable Z hw power cart fam act
    (fun f h fh cell => fixed f h fh (fun k x l y xy =>
      ⟨(cell k x l y xy).1,trim nj (cell k x l y xy).2⟩)) hj hN lay fin ht inj (fun E h => box E h.1 h.2)
  exact ⟨s,hs,ds,m,hm,sum,lt,C,fin,src,remainder Z hw power hm lt sel src,
    I,a,ha,ja,inj,boxes,all⟩

theoremₛ uniformForest_in_model : UniformForest_d pairs := by
  intro w P X T R b D V A S z F G r hw power sys ord reg fam act q hq ne
  obtain_dep ⟨p,pq,n,hn,_,fixed⟩ := stable Z sys reg hq ne
  obtain ⟨hp,np⟩ := ((reg.1 q).mp hq).1 p pq
  obtain_dep ⟨W,wo,pw,low⟩ := ropen_condition_l zf ord hp np
  have wa := (reg.1 W).mpr wo
  have wq := (reg.2.2 W q).mpr ⟨wa,hq,low q ((reg.1 q).mp hq) pq⟩
  refine ⟨W,wa,fun eq => reg.2.1 p (eq ▸ pw),wq,n,hn,?_⟩
  apply run_of_stable Z hw power sys.1 fam act.1
  intro f h fh cell
  obtain_dep ⟨_,_,_,lift⟩ := ((act.2.2 f h).mp fh).2
  obtain_dep ⟨U,hu,qu⟩ := lift.1.1.1.2.2 q hq
  have pu := fixed f h ((act.2.2 f h).mp fh).2 cell U qu
  exact ⟨U,hu,qu,(reg.2.2 W U).mpr ⟨wa,hu,low U ((reg.1 U).mp hu) pu⟩⟩

def uniformForest : Sentence := ⟨uniformForest_m,uniformForest_m_freeClosed⟩

theoremₛ derives_uniformForest : Derives ZFC uniformForest := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (uniformForest_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (uniformForest_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
