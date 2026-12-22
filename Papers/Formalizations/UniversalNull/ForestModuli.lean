import Formalizations.UniversalNull.ForestRead

/-! Both moduli in the actual extension. Finite separation is imposed
before choosing the pair of branches, not just almost everywhere. -/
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

open RandomInput Guardrail.Prediction
variable {N : Structure.{u}} (Z' : N.Models ZFC) (e : M.Domain → N.Domain)
    (inj : Function.Injective e)
    (all : ∀ q v, N.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
variable {Ω : M.Domain → Prop} {S' P' f' x' y' u' v' : N.Domain}
    (gen : Generic_d M D V D Ω) (gs : ∀ v, N.mem v S' ↔ ∃ p, Ω p ∧ e p = v)
    (hw : M.IsOmega w) (py : M.IsPowerSetOf P w)
    (sys : System_d pairs w P X T R b D V)
    (bits : RowQuotient.Bits M w T R H K)
    (hk : M.mem k w) (py' : N.IsPowerSetOf P' (e w))
local_alias "edge" => image_entry_iff_l e inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l e inj all

variable (ord : Cond_order_d M T R T) (hb : M.mem b T)
    (ff : N.IsSetFunctionFromTo (pairing Z') f' P' P')
    (reads : Reads_d N (e w) (e P) S' (e H) (e k) f')

include Z Z' inj all gen gs hw py sys bits hk py' ord hb ff reads

theoremₛ reading_uniform : Uniform_d N (e w) f' := by
  intro j hj
  obtain_dep ⟨n,hn,rfl⟩ := (all w j).mp hj
  obtain_dep ⟨p,gp,dec⟩ := generic_decisions Z hw ord hb sys bits hk hn gen
  obtain_dep ⟨fp,m,hm,lev⟩ := (sys.2.1 p).mp (gen.proper p gp).1
  refine ⟨e m,(mem).mpr hm,?_⟩
  intro x y u v xy uv xu i hi
  obtain_dep ⟨l,ln,rfl⟩ := (all n i).mp hi
  have hl := (hw.isOrdinal kp).transitive n hn l ln
  have nat := (checked_law Z Z' e inj all hw py).1
  obtain_dep ⟨t,ht,tx⟩ := old_prefix Z Z' e inj all hw nat py x hm
  obtain_dep ⟨a,ha,ta⟩ := lookup Z sys.1 fp hk ht
  have stable := stable_answer bits ha (dec t ht a ta l ln)
  have yes := read_level Z Z' e inj all gen gs hw py sys bits hk py' gp hm lev
    (reads x y xy) (ff.input_mem_of_pairMember xy) ht (flip tx) ta hl stable
  have no := read_level Z Z' e inj all gen gs hw py sys bits hk py' gp hm lev
    (reads u v uv) (ff.input_mem_of_pairMember uv) ht (flip (link tx xu)) ta hl stable
  exact yes.trans no.symm

omit Z' inj all gs py' ff reads bits in
theoremₛ generic_separation (split : Split_d M w T R H) (hn : M.mem n w) :
    ∃ p, Ω p ∧ ∃ m, M.mem m w ∧ Distinct_d M P T R H p k m n := by
  obtainₛ U,cut := ⟪p ∈ D | ∃ m ∈ w, distinct_sat_l(P,T,R,H,p,k,m,n)⟫
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  obtain_dep ⟨q,gq,hq⟩ := gen.meets p gp U (by
    intro r hr
    obtain_dep ⟨s,hs,sr,wit⟩ := separate_level Z hw py ord hb sys split hk hn r hr.1
    exact ⟨s,⟨hs,fun eq => KP.mem_irrefl_d kp D (eq ▸ hs),sr⟩,(cut s).mpr ⟨hs,wit⟩⟩)
  exact ⟨q,gq,((cut q).mp hq).2⟩

theoremₛ reading_separates (split : Split_d M w T R H) : Separates_d N (e w) f' := by
  intro j hj
  obtain_dep ⟨n,hn,rfl⟩ := (all w j).mp hj
  obtain_dep ⟨p,gp,m,hm,apart⟩ := generic_separation Z gen hw py sys hk ord hb split hn
  obtain_dep ⟨fp,l,hl,lp⟩ := (sys.2.1 p).mp (gen.proper p gp).1
  obtain_dep ⟨s,hs,ls,ns⟩ := join_nat Z hw hl hn
  have lev := level_mono lp ls
  refine ⟨e m,(mem).mpr hm,?_⟩
  intro x y u v xy uv yv
  have nat := (checked_law Z Z' e inj all hw py).1
  obtain_dep ⟨t,ht,tx⟩ := old_prefix Z Z' e inj all hw nat py x hs
  obtain_dep ⟨r,hr,ru⟩ := old_prefix Z Z' e inj all hw nat py u hs
  have ns' := (image_subset_iff_l e inj all).mpr ns
  by_cases same : Agree_d M n t r
  · exact link (flip (trim ns' tx)) (link ((old_agree e inj all).mpr same) (trim ns' ru))
  obtain_dep ⟨a,ha,ta⟩ := lookup Z sys.1 fp hk ht
  obtain_dep ⟨c,hc,rc⟩ := lookup Z sys.1 fp hk hr
  obtain_dep ⟨i,im,opp⟩ := apart t ht r hr same a c ta rc
  have hi := (hw.isOrdinal kp).transitive m hm i im
  have aa := ord.refl a ha
  have cc := ord.refl c hc
  have ac := opp a ha c hc aa cc
  have sa : Stable_d M T R H a i :=
    fun z hz za => (opp z hz c hc za cc).trans ac.symm
  have sc : Stable_d M T R H c i := by
    intro z hz zc
    have neg := (opp a ha z hz aa zc).symm.trans ac
    exact ⟨fun iz => Classical.byContradiction fun nc => neg.mpr nc iz,
      fun ic => (bits.down c z hc hz zc i).1 ic⟩
  have left := read_level Z Z' e inj all gen gs hw py sys bits hk py' gp hs lev
    (reads x y xy) (ff.input_mem_of_pairMember xy) ht (flip tx) ta hi sa
  have right := read_level Z Z' e inj all gen gs hw py sys bits hk py' gp hs lev
    (reads u v uv) (ff.input_mem_of_pairMember uv) hr (flip ru) rc hi sc
  have bad := (left.symm.trans ((yv (e i) ((mem).mpr im)).trans right)).symm.trans ac
  exact (iff_not_self bad).elim

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
