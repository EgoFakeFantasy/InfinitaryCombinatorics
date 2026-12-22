import Formalizations.UniversalNull.SlotSeparation

/-! Density of finite separation on any specified key and at any
specified input level. The same output length works for all pairs. -/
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
set_predicate Distinct_d / distinct_m (P T R H p k m n) in M :=
  ⟪∀ x ∈ P, ∀ y ∈ P, ¬ CantorMass.agree_sat_l(n,x,y) →
    ∀ a c, label_sat_l(p,k,x,a) → label_sat_l(p,k,y,c) → ∃ l ∈ m, opposite_sat_l(T,R,H,a,c,l)⟫

set_predicate SeparationDense_d / separationDense_m (w P T R H D V k n) in M :=
  ⟪∀ p ∈ D, ∃ q ∈ D, entry_sat_l(q,p,V) ∧ ∃ m ∈ w, Distinct_d(P,T,R,H,q,k,m,n)⟫
end

theoremₛ row_at (hw : M.IsOmega w) (py : M.IsPowerSetOf P w) (hn : M.mem n w)
    (pn : M.IsPowerSetOf U n) (slots : M.IsCartesianProduct pairs I n U)
    (sys : System_d pairs w P X T R b D V)
    (hp : M.mem p D) (lp : Level_d M w P b p n) (ff : fn f I T)
    (rp : Records_d M I p f) (hk : M.mem k n) (hx : M.mem x P) (pa : Label_d M p k x a) :
    ∃ i, M.mem i I ∧ Slot_d M n i k x ∧ ent i a f := by
  obtain_dep ⟨i,hi,y,ky,yn,xy⟩ := slot_exists Z pn slots hk x
  obtain ⟨_,kw,_,hy⟩ := slot_coords Z hw py hn pn slots hi ky
  obtain_dep ⟨d,_,id'⟩ := ff.2.2 i hi
  have same := unique Z ((sys.2.1 p).mp hp).1 (rp i hi k y ky d id')
    (lp.2 k kw x hx y hy xy a pa)
  exact ⟨i,hi,⟨y,ky,yn,xy⟩,same ▸ id'⟩

include Z in
theoremₛ deeper (hw : M.IsOmega w) (hk : M.mem k w) (hn : M.mem n w)
    (lp : Level_d M w P b p l) (hl : M.mem l w) :
    ∃ s, M.mem s w ∧ M.mem k s ∧ M.MemberSubset n s ∧ Level_d M w P b p s := by
  obtain_dep ⟨j,sj,hj⟩ := hw.1.2 k hk
  obtain_dep ⟨t,ht,jt,nt⟩ := join_nat Z hw hj hn
  obtain_dep ⟨s,hs,ts,ls⟩ := join_nat Z hw ht hl
  exact ⟨s,hs,ts k (jt k sj.predecessor_mem),fun i hi => ts i (nt i hi),level_mono lp ls⟩

theoremₛ separate_level (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (ord : Cond_order_d M T R T) (hb : M.mem b T) (sys : System_d pairs w P X T R b D V)
    (split : Split_d M w T R H) (hk : M.mem k w) (hn : M.mem n w) :
    SeparationDense_d M w P T R H D V k n := by
  intro p hp
  obtain_dep ⟨_,l,hl,lp⟩ := (sys.2.1 p).mp hp
  obtain_dep ⟨s,hs,ks,ns,ps⟩ := deeper Z hw hk hn lp hl
  obtainₛ U,pu := ⟪𝒫(s)⟫
  obtainₛ I,slots := ⟪s × U⟫ using pairs
  obtainₛ J,prod := ⟪I × I⟫ using pairs
  have fin := ZF.finite_product_l pairs zf hw ⟨s,hs,CantorMass.refl Z s⟩ (small_words Z hw hs pu) slots
  obtain_dep ⟨f,ff,rf⟩ := record Z hw py hs pu slots sys hp
  obtain_dep ⟨g,gg,gf,m,hm,apart⟩ := separate_row Z hw ord split ff fin prod
  obtain_dep ⟨q,hq,qs,rg⟩ := install Z hw py hs pu slots sys hb gg
  have qp := (row_order Z hw py hs pu slots sys ord hb hq qs gg rg hp ps ff rf).mpr gf
  refine ⟨q,hq,qp,m,hm,?_⟩
  intro x hx y hy diff a c qa qc
  obtain_dep ⟨i,hi,⟨u,ku,_,xu⟩,ia⟩ := row_at Z hw py hs pu slots sys hq qs gg rg ks hx qa
  obtain_dep ⟨j,hj,⟨v,kv,_,yv⟩,jc⟩ := row_at Z hw py hs pu slots sys hq qs gg rg ks hy qc
  have ne : i ≠ j := by
    intro eq
    subst j
    have same := (kpair_injective_l M ku kv).2
    subst v
    exact diff (trim ns (link xu (flip yv)))
  obtain_dep ⟨z,key⟩ := (pairs).total i j
  exact apart z ((prod z).mpr ⟨i,hi,j,hj,key⟩) i j key ne a c ia jc

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
