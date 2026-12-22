import Formalizations.UniversalNull.ForestModuli
import Formalizations.UniversalNull.TwinForcing
import Formalizations.UniversalNull.LaneForest

/-! Product-forced inequality gives, on the very same forest, a total
injective chart at every key. The old Cantor space is a parameter for
reading the generic. Both the domain and range tests are recomputed. -/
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

open RandomInput Insertion Guardrail.Prediction

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate Evaluation_d / evaluation_m (S H k Q w) bound in M using I₀ :=
  ⟪∃ P f, Formula.satisfies_isPowerSet_iff(P,w) ∧
    Formula.satisfies_isFunctionFromTo_iff(f,P,P) ∧ reads_sat_l(w,Q,S,H,k,f) ∧
    RandomInput.uniform_sat_l(w,f) ∧ separates_sat_l(w,f) ∧ chart_sat_l(w,P,P,f)⟫
end

variable (M : Structure.{u}) in
set_predicate NamesChart_d / namesChart_m (w P H k D V t) in M :=
  ⟪∃ a h j r v, gname_sat_l(D,t,a) ∧ check_sat_l(t,H,h) ∧ check_sat_l(t,k,j) ∧
      check_sat_l(t,P,r) ∧ check_sat_l(t,w,v) ∧
      force_all_anchor_sat_l[⟨evaluation_m,evaluation_m_freeClosed⟩] (rowₛ[a,h,j,r,v],D,V,D)⟫

theoremₛ force_reading (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega w) (py : M.IsPowerSetOf P w) (ord : Cond_order_d M T R T)
    (hb : M.mem b T) (sys : System_d pairs w P X T R b D V)
    (ht : M.mem t D) (top : ∀ p, M.mem p D → ent p t V)
    (bits : RowQuotient.Bits M w T R H K) (split : Split_d M w T R H)
    (hk : M.mem k w) : NamesChart_d M w P H k D V t := by
  have O := order Z sys ord
  obtain_dep ⟨a,ng⟩ := gname_exists_l zf ht
  obtain_dep ⟨h,ch,nh,_⟩ := zf_check_l M zf ht H
  obtain_dep ⟨j,cj,nj,_⟩ := zf_check_l M zf ht k
  obtain_dep ⟨r,cr,nr,_⟩ := zf_check_l M zf ht P
  obtain_dep ⟨v,cv,nv,_⟩ := zf_check_l M zf ht w
  refine ⟨a,h,j,r,v,ng,ch,cj,cr,cv,?_⟩
  intro p hp ne
  apply forces_countable_l O zf enum onto evaluation_m evaluation_m_freeClosed _
    (Fin.cases ng.1 (Fin.cases nh (Fin.cases nj (Fin.cases nr
      (Fin.cases nv (fun i => i.elim0)))))) hp ne
  intro Ω gen gp ξ val
  have gt := gen.upward p t gp ht (top p hp)
  have ez := preserves_zfc_l O Z gen
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l O zf gen gt
  let N := extension_l M zf D V D Ω
  have gs := gname_value_l zf O gen ng (val 0) e chk
  have ew : ξ.bound 4 = e w := qval_unique_l (val 4) (chk w v cv)
  have ep : ξ.bound 3 = e P := qval_unique_l (val 3) (chk P r cr)
  have ek : ξ.bound 2 = e k := qval_unique_l (val 2) (chk k j cj)
  have eh : ξ.bound 1 = e H := qval_unique_l (val 1) (chk H h ch)
  apply (evaluation_sat_l (pairing ez) ez.1 ξ).mpr
  change Evaluation_d _ (ξ.bound 0) (ξ.bound 1) (ξ.bound 2) (ξ.bound 3) (ξ.bound 4)
  rw [ew,ep,ek,eh]
  obtain_dep ⟨P',py'⟩ := ZF.exists_powerSet (ZFC.models_zf_l ez) (e w)
  obtain_dep ⟨f,ff,read⟩ := make_reading ez py' (e P) (ξ.bound 0) (e H) (e k)
  have uf := reading_uniform Z ez e inj all gen gs hw py sys bits hk py' ord hb ff read
  have sep := reading_separates Z ez e inj all gen gs hw py sys bits hk py' ord hb ff read split
  exact ⟨P',f,py',ff,read,uf,sep,
    separating_chart ez (checked_law Z ez e inj all hw py).1 py' ff uf sep⟩

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate InjectiveSampler_d / injectiveSampler_m () bound in M using I₀ :=
  ⟪∀ w P T R b H K C S f g, Formula.satisfies_isOmega_iff(w) →
    Formula.satisfies_isPowerSet_iff(P,w) → cond_order_sat_l(T,R,T) →
    b ∈ T → (∀ p ∈ T, entry_sat_l(p,b,R)) → decisions_sat_l(w,T,R,H,K) →
    ordinary_sat_l(T,R,T,R,C,S) → cond_order_sat_l(C,S,C) →
    projection_sat_l(C,S,T,R,f) → projection_sat_l(C,S,T,R,g) →
    coords_sat_l(C,f,g) → independent_sat_l(w,H,C,S,f,g) →
    ∃ X D V t, system_sat_l(w,P,X,T,R,b,D,V) ∧ cond_order_sat_l(D,V,D) ∧
      t ∈ D ∧ (∀ p ∈ D, entry_sat_l(p,t,V)) ∧
      (∀ u v, Prefix.reorders_sat_l(w,P,D,V,u,v) → entry_sat_l(t,t,v)) ∧
      ∀ k ∈ w, namesChart_sat_l(w,P,H,k,D,V,t)⟫

theoremₛ injective_sampler (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    InjectiveSampler_d pairs := by
  intro w P T R b H K C S f g hw py ord hb top dec sq co left right axes force
  have bits := to_bits ord dec
  have split := split_of_product Z enum onto ord bits sq co left right axes
    (different_in_product Z ord bits co left right force)
  obtain_dep ⟨X,D,V,sys⟩ := build Z w P T R b
  obtain_dep ⟨t,ht,greatest,fixed⟩ := Prefix.invariant_top Z hw sys hb top
  exact ⟨X,D,V,t,sys,order Z sys ord,ht,greatest,fixed,
    fun _ hk => force_reading Z enum onto hw py ord hb sys ht greatest bits split hk⟩

def injectiveSampler : Sentence := ⟨injectiveSampler_m,injectiveSampler_m_freeClosed⟩

theoremₛ derives_injectiveSampler : Derives ZFC injectiveSampler := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  exact (injectiveSampler_sat_l (pairing z) z.1 η).mpr (injective_sampler z enum onto)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
