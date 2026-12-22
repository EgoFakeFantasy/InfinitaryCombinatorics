import Formalizations.UniversalNull.FiniteRequirements

/-! Simultaneous separation of a finite row of labels. H is the table
of positive bit decisions in the label order. A pair of strengthened
labels can force opposite bits even when the two original labels coincide. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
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


section
variable (M : Structure.{u})
set_predicate Opposite_d / opposite_m (T R H p q i) in M :=
  ⟪∀ r ∈ T, ∀ s ∈ T, entry_sat_l(r,p,R) → entry_sat_l(s,q,R) →
    (entry_sat_l(i,r,H) ↔ ¬ entry_sat_l(i,s,H))⟫

set_predicate Split_d / split_m (w T R H) in M :=
  ⟪∀ p ∈ T, ∀ q ∈ T, ∃ r ∈ T, ∃ s ∈ T, entry_sat_l(r,p,R) ∧ entry_sat_l(s,q,R) ∧
    ∃ i ∈ w, Opposite_d(T,R,H,r,s,i)⟫

set_predicate Apart_d / apart_m (K T R H g m) in M :=
  ⟪∀ z ∈ K, ∀ i j, kpair_sat_l(z,i,j) → ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) →
    ∀ p q, entry_sat_l(i,p,g) → entry_sat_l(j,q,g) → ∃ l ∈ m, Opposite_d(T,R,H,p,q,l)⟫
end

variable (C : kpair_convention_l.Interpretation M) in
set_predicate SeparatedRow_d / separatedRow_m (w I T R H f K) in M using C :=
  ⟪∃ g, Formula.satisfies_isFunctionFromTo_iff(g,I,T) ∧ rowLe_sat_l(I,R,g,f) ∧
    ∃ m ∈ w, apart_sat_l(K,T,R,H,g,m)⟫

theoremₛ row_trans (ord : Cond_order_d M T R T) (ff : fn f I T) (gg : fn g I T)
    (hh : fn h I T) (hg : RowLe_d M I R h g) (gf : RowLe_d M I R g f) :
    RowLe_d M I R h f := by
  intro i hi a b ia ib
  obtain_dep ⟨d,hd,id'⟩ := gg.2.2 i hi
  exact ord.trans a d b (hh.output_mem_of_pairMember ia) hd (ff.output_mem_of_pairMember ib)
    (hg i hi a d ia id') (gf i hi d b id' ib)

theoremₛ opposite_mono (ord : Cond_order_d M T R T)
    (ha : M.mem a T) (hb : M.mem b T) (hc : M.mem c T) (hd : M.mem d T)
    (ca : ent c a R) (db : ent d b R) (op : Opposite_d M T R H a b i) :
    Opposite_d M T R H c d i := by
  intro r hr s hs rc sd
  exact op r hr s hs (ord.trans r c a hr hc ha rc ca) (ord.trans s d b hs hd hb sd db)

theoremₛ apart_mono (ord : Cond_order_d M T R T) (gg : fn g I T) (hh : fn h I T)
    (hg : RowLe_d M I R h g) (mn : M.MemberSubset m n) (old : Apart_d M K T R H g m) :
    Apart_d M K T R H h n := by
  intro z hz i j key ne p q ip jq
  have hi := hh.input_mem_of_pairMember ip
  have hj := hh.input_mem_of_pairMember jq
  obtain_dep ⟨a,ha,ia⟩ := gg.2.2 i hi
  obtain_dep ⟨b,hb,jb⟩ := gg.2.2 j hj
  obtain_dep ⟨l,hl,op⟩ := old z hz i j key ne a b ia jb
  exact ⟨l,mn l hl,opposite_mono ord ha hb (hh.output_mem_of_pairMember ip)
    (hh.output_mem_of_pairMember jq) (hg i hi p a ip ia) (hg j hj q b jq jb) op⟩

/-- Refine exactly two entries and keep all previously separated pairs. -/
theoremₛ add_pair (hw : M.IsOmega w) (ord : Cond_order_d M T R T)
    (split : Split_d M w T R H) (ff : fn f I T) (hi : M.mem i I) (hj : M.mem j I)
    (key : KPair_d M z i j) (old : SeparatedRow_d pairs w I T R H f K)
    (ins : ∀ x, M.mem x L ↔ M.mem x K ∨ x = z) :
    SeparatedRow_d pairs w I T R H f L := by
  obtain_dep ⟨g,gg,gf,m,hm,prev⟩ := old
  by_cases ne : i = j
  · refine ⟨g,gg,gf,m,hm,?_⟩
    intro y hy u v uv diff
    rcases (ins y).mp hy with hk | rfl
    · exact prev y hk u v uv diff
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key uv
    exact (diff ne).elim
  obtain_dep ⟨a,ha,ia⟩ := gg.2.2 i hi
  obtain_dep ⟨b,hb,jb⟩ := gg.2.2 j hj
  obtain_dep ⟨c,hc,d,hd,ca,db,l,hl,op⟩ := split a ha b hb
  obtain_dep ⟨r,rr,rg,ic,unchanged⟩ := change_label Z ord gg hi ia hc ca
  obtain_dep ⟨s,ss,sr,jd,fixed⟩ := change_label Z ord rr hj (unchanged j (Ne.symm ne) b jb) hd db
  obtain_dep ⟨t,succ,ht⟩ := hw.1.2 l hl
  obtain_dep ⟨n,hn,mn,tn⟩ := join_nat Z hw hm ht
  have sg := row_trans Z ord gg rr ss sr rg
  refine ⟨s,ss,row_trans Z ord ff gg ss sg gf,n,hn,?_⟩
  intro y hy u v uv diff p q up vq
  rcases (ins y).mp hy with hk | rfl
  · exact apart_mono Z ord gg ss sg mn prev y hk u v uv diff p q up vq
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key uv
  have cp := ss.1.2 _ _ _ (fixed _ ne c ic) up
  have dq := ss.1.2 _ _ _ jd vq
  exact ⟨l,tn l succ.predecessor_mem,cp ▸ dq ▸ op⟩

theoremₛ separate_row (hw : M.IsOmega w) (ord : Cond_order_d M T R T)
    (split : Split_d M w T R H) (ff : fn f I T) (fin : Finite_d pairs w I)
    (prod : M.IsCartesianProduct pairs J I I) : SeparatedRow_d pairs w I T R H f J := by
  obtainₛ U,pu := ⟪𝒫(J)⟫
  obtainₛ W,read := ⟪K ∈ U | separatedRow_sat_l(w,I,T,R,H,f,K)⟫ using pairs
  refine finite_requirements Z hw (ZF.finite_product_l pairs zf hw fin fin prod) pu read ?_ ?_
  · intro K empty
    obtain_dep ⟨o,_,ho⟩ := hw.1.1
    refine ⟨f,ff,?_,o,ho,fun z hz => (empty z hz).elim⟩
    intro i _ a b ia ib
    exact ff.1.2 i a b ia ib ▸ ord.refl a (ff.output_mem_of_pairMember ia)
  intro K z L _ hz old ins
  obtain_dep ⟨i,hi,j,hj,key⟩ := (prod z).mp hz
  exact add_pair Z hw ord split ff hi hj key old ins

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
