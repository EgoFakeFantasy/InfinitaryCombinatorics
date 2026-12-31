import Formalizations.UniversalNull.PrefixBox
import Formalizations.UniversalNull.PrefixPlacement

/-! The spatial part of forest compression. The chosen finite layout
and a full cylinder box precede the tuple of targets. This result is
internal to one model. Applying it to a new random tuple requires a
separate transfer of the codes to the sampling extension. -/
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

theoremₛ precision (hw : M.IsOmega w) (hj : M.mem j w) (hd : M.mem d w) :
    ∃ s, M.mem s w ∧ M.mem d s ∧ ∃ m, M.mem m w ∧ plus m j s ∧ M.mem j m := by
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain_dep ⟨a,sa,ha⟩ := hw.1.2 o ho
  obtain_dep ⟨b,sb,hb⟩ := hw.1.2 d hd
  obtain_dep ⟨s,hs,as',bs⟩ := join_nat Z hw ha hb
  have os := as' o sa.predecessor_mem
  have wo := hw.isOrdinal kp
  obtain_dep ⟨m,sum,_⟩ := ZF.ordinalAddition_existsUnique zf pairs j (wo.mem hs)
  exact ⟨s,hs,bs d sb.predecessor_mem,m,ZF.ordinalAddition_mem_omega zf pairs hw hj hs sum,sum,
    (ZF.ordinalAddition_mem_iff zf pairs (wo.mem hs) sum).mpr
      (.inr ⟨o,os,(ZF.ordinalAddition_zero_iff zf pairs empty).mpr rfl⟩)⟩

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate BoxCompression_d / boxCompression_m () bound in M using K₀ :=
  ⟪∀ w P X T R b D V A S z F G r, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isPowerSet_iff(P,w) → system_sat_l(w,P,X,T,R,b,D,V) →
    regular_sat_l(D,V,A,S,z) → family_sat_l(w,P,X,F) → acts_sat_l(w,P,D,V,A,S,F,G,r) →
    ∀ q ∈ A, ¬ Formula.satisfies_extensionalEq_iff_eq(q,z) →
      ∃ p ∈ q, ∃ n ∈ w, level_sat_l(w,P,b,p,n) ∧
      ∀ L ∈ w, ∀ j ∈ w, n ⊆ j → ∀ Y, selected_sat_l(P,L,j,Y) → ∀ d ∈ w,
      ∃ s ∈ w, d ∈ s ∧ ∃ m ∈ w, Formula.satisfies_isOrdinalAddition_iff(m,j,s) ∧ j ∈ m ∧
      ∃ C, finite_sat_l(w,C) ∧ sources_sat_l(L,j,m,Y,C) ∧ remainder_sat_l(w,P,L,j,m,Y,C) ∧
      ∃ I, ∃ t ∈ w, Formula.satisfies_isInjectionFromTo_iff(I,C,P) ∧
        (∀ c ∈ C, ∃ x U, entry_sat_l(c,x,I) ∧ tube_sat_l(P,t,x,U) ∧ ¬ CantorMass.null_sat_l(w,P,U)) ∧
        ∀ E, Formula.satisfies_isFunctionFromTo_iff(E,C,P) →
          (∀ c x y, entry_sat_l(c,x,I) → entry_sat_l(c,y,E) → CantorMass.agree_sat_l(t,x,y)) →
          targets_sat_l(P,j,C,E) ∧ ∃ a ∈ w, j ⊆ a ∧ ∀ l ∈ w, a ⊆ l →
            ∃ f ∈ F, ∃ h ∈ G, entry_sat_l(f,h,r) ∧
              (∀ U, entry_sat_l(q,U,h) → p ∈ U) ∧
              (∀ c ∈ C, ∀ k i b y, tile_sat_l(c,k,i,b) → entry_sat_l(c,y,E) →
                ∀ u ∈ P, ∀ v ∈ P, replaces_sat_l(w,P,i,b,l,y,u,v) → point_sat_l(f,k,u,k,v)) ∧
              (∀ k ∈ w, ∀ x ∈ P,
                (∀ c ∈ C, ∀ i b y, tile_sat_l(c,k,i,b) → entry_sat_l(c,y,E) →
                  ¬ CantorMass.agree_sat_l(i,b,x) ∧ ¬ CantorMass.agree_sat_l(l,y,x)) →
                point_sat_l(f,k,x,k,x))⟫

theoremₛ boxCompression_in_model : BoxCompression_d pairs := by
  intro w P X T R b D V A S z F G r hw power sys reg fam act q hq ne
  obtain_dep ⟨p,pq,n,hn,level,place⟩ := placement_in_model Z w P X T R b D V A S z F G r
    hw power sys reg fam act q hq ne
  refine ⟨p,pq,n,hn,level,?_⟩
  intro L hL j hj nj Y sel d hd
  obtain_dep ⟨s,hs,ds,m,hm,sum,lt⟩ := precision Z hw hj hd
  have jm := ((hw.isOrdinal kp).mem hm).transitive.memberSubset lt
  obtain_dep ⟨C,fin,src⟩ := sources Z hw hL hm j Y
  obtain_dep ⟨N,hN,lay⟩ := layout Z hw hL hm (fun i hi => jm i (nj i hi)) src P
  obtain_dep ⟨I,t,ht,inj,box⟩ := target_box Z hw power hm jm (n := j) (fun _ h => h) fin src
  refine ⟨s,hs,ds,m,hm,sum,lt,C,fin,src,remainder Z hw power hm lt sel src,I,t,ht,inj,?_,?_⟩
  · intro c hc
    obtain_dep ⟨x,_,cx⟩ := inj.1.2.2 c hc
    obtain_dep ⟨U,cyl⟩ := tube Z P t x
    exact ⟨x,U,cx,cyl,tube_positive Z hw power ht cyl⟩
  intro E fn near
  have tgt := box E fn near
  have weak : Targets_d pairs P n C E := by
    refine ⟨tgt.1,?_⟩
    intro c hc k i b y ct cy
    obtain ⟨by',off⟩ := tgt.2 c hc k i b y ct cy
    exact ⟨trim nj by',off⟩
  obtain_dep ⟨o,ho,run⟩ := place N hN C E fin lay weak
  obtain_dep ⟨a,ha,ja,oa⟩ := join_nat Z hw hj ho
  exact ⟨tgt,a,ha,ja,fun l hl al => run l hl (fun i hi => al i (oa i hi))⟩

def boxCompression : Sentence := ⟨boxCompression_m,boxCompression_m_freeClosed⟩

theoremₛ derives_boxCompression : Derives ZFC boxCompression := by
  apply FirstOrderSemantics.complete_l Values.extensionality
  intro N z
  rw [Structure.satisfiesSentence_iff]
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact fun f => (boxCompression_sat_l I₀ z.1 (ZFC.models_zf_l z)
    (⟨Fin.elim0,f⟩ : Env N 0)).mpr (boxCompression_in_model z)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
