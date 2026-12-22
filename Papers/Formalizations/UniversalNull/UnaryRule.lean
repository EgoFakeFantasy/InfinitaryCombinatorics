import Formalizations.UniversalNull.UnaryAction

/-! Flatten a key replacement followed by a payload replacement into
one prefix replacement on Cantor space. Bounds are internal naturals. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open RandomInput
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable (hw : M.IsOmega w) (py : pow P w) (prod : M.IsCartesianProduct pairs X w P)
    (hN : M.mem N w) (pieces : Pieces_d pairs w P X N f)

theoremₛ joined_depth (hw : M.IsOmega w) (hN : M.mem N w) :
    ∃ m, M.mem m w ∧ M.mem N m ∧ ∀ i, M.mem i w → M.MemberSubset i N →
      ∀ l, M.mem l N → ∃ j, M.mem j m ∧ plus j i l := by
  have wo := hw.isOrdinal kp
  obtain_dep ⟨s,sN,hs⟩ := hw.1.2 N hN
  obtain_dep ⟨m,hm,_,sm,lim⟩ := depth Z hw hN hs
  refine ⟨m,hm,sm N sN.predecessor_mem,?_⟩
  intro i hi small l hl
  have is' : M.mem i s := by
    rcases wo.compare_eq_l Z.1 hi hN with eq | lt | gt
    · exact eq.symm ▸ sN.predecessor_mem
    · exact (sN i).mpr (.inl lt)
    exact (KP.mem_irrefl_d kp N (small N gt)).elim
  obtain_dep ⟨j,sum,_⟩ := ZF.ordinalAddition_existsUnique zf pairs i (wo.mem (wo.transitive N hN l hl))
  obtain_dep ⟨v,iv,_⟩ := ZF.ordinalAddition_existsUnique zf pairs i (wo.mem hN)
  exact ⟨j,lim i is' v iv j ((ZF.ordinalAddition_mem_iff zf pairs (wo.mem hN) iv).mpr
    (.inr ⟨l,hl,sum⟩)),sum⟩

include hw py hN pieces in
theoremₛ unary_rules :
    ∃ m, M.mem m w ∧ ∀ a b, M.mem a P → M.mem b P → UnaryMove_d pairs w P f a b →
      ∃ r, M.mem r m ∧ ∃ s, M.mem s m ∧ ∀ u v, M.mem u P → M.mem v P →
        Agree_d M m a u → UnaryMove_d pairs w P f u v → Replaces_d pairs w P r a s b u v := by
  obtain_dep ⟨m,hm,nm,limit⟩ := joined_depth Z hw hN
  have wo := hw.isOrdinal kp
  have below := (wo.mem hm).transitive.memberSubset nm
  have nw := wo.transitive.memberSubset hN
  refine ⟨m,hm,?_⟩
  intro a b ha hb step
  by_cases full : M.MemberSubset N a
  · have eq := outside_fixed Z pieces full step hw py ha hb
    subst b
    refine ⟨N,nm,N,nm,?_⟩
    intro u v hu hv au uv
    have eq := outside_fixed Z pieces (fun i hi => (au i (below i hi)).mp (full i hi)) uv hw py hu hv
    subst v
    obtain_dep ⟨t,ht,tu⟩ := strip Z hw py (trim below au)
    exact ⟨t,ht,tu,tu⟩
  rcases step with ⟨rfl,_⟩ | ⟨k,hk,l,hl,x,hx,y,hy,ax,yb,xy⟩
  · exact (full nw).elim
  have kn : M.mem k N := by
    rcases wo.compare_eq_l Z.1 hN hk with eq | lt | gt
    · exact (full (fun i hi => (unary_read Z ax).1 i (eq ▸ hi))).elim
    · exact (full (fun i hi => (unary_read Z ax).1 i ((wo.mem hk).transitive N lt i hi))).elim
    exact gt
  have ln : M.mem l N := Classical.byContradiction fun no =>
    no (((pieces.2 k x l y xy).1 (.inr no)).1 ▸ kn)
  obtain_dep ⟨i,hi,il,make,left⟩ := unary_rule Z hw py hN kn ax
  obtain_dep ⟨j,hj,jl,_,right⟩ := unary_rule Z hw py hN ln yb
  obtain_dep ⟨d,hd,c,hc,_,law⟩ := (pieces.2 k x l y xy).2 kn
  obtain_dep ⟨r,hr,id'⟩ := limit i hi il d hd
  obtain_dep ⟨s,hs,jc⟩ := limit j hj jl c hc
  refine ⟨r,hr,s,hs,?_⟩
  intro u v hu hv au uv
  obtain_dep ⟨x',hx',xu⟩ := make u (trim below au)
  have ag := (agreement Z hw hi (nw d hd) id' (left a x ax) (left u x' xu)).mpr
    (trim ((wo.mem hm).transitive.memberSubset hr) au)
  obtain_dep ⟨t,ht,tx⟩ := strip Z hw py ag
  obtain_dep ⟨y',hy',ty⟩ := attach Z hw py (nw c hc) y t
  obtain_dep ⟨v',hv',yv⟩ := unary_make Z hw py hl y'
  have eq := unique_move Z hw py pieces hv hv' uv
    (.inr ⟨k,hk,l,hl,x',hx',y',hy',xu,yv,law x' hx' y' hy' ⟨t,ht,tx,ty⟩⟩)
  subst v'
  exact ⟨t,ht,nest Z hw hi (nw d hd) id' (left a x ax) tx (left u x' xu),
    nest Z hw hj (nw c hc) jc (right b y yb) ty (right v y' yv)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
