import Formalizations.UniversalNull.CoupledQuotient

/-! Disintegration over an exhaustive marginal. One forced probability
on the whole quotient completion realizes all the prescribed prices. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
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
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Disintegration
open Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

variable (M : Structure.{u}) in
set_predicate ForcesCoupled_d / forcesCoupled_m (D V b w B A R o L P) in M :=
  ⟪∃ g l u r a h k t, gname_sat_l(D,b,g) ∧ check_sat_l(b,L,l) ∧ check_sat_l(b,o,u) ∧
    check_sat_l(b,R,r) ∧ check_sat_l(b,A,a) ∧ check_sat_l(b,B,h) ∧ check_sat_l(b,w,k) ∧
    check_sat_l(b,P,t) ∧ force_all_anchor_sat_l[⟨coupled_m,coupled_m_freeClosed⟩]
      (rowₛ[g,l,u,r,a,h,k,t],D,V,D)⟫

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Disintegrate_d / disintegrate_m () bound in M using K₀ :=
  ⟪∀ w D V b B S z A R o L J I H F P, Formula.satisfies_isOmega_iff(w) →
    cond_order_sat_l(D,V,D) → b ∈ D → (∀ p ∈ D, entry_sat_l(p,b,V)) →
    Forest.regular_sat_l(D,V,B,S,z) → BooleanZF.cba_sat_l(B,S,z) →
    BooleanZF.cba_sat_l(A,R,o) → BooleanZF.cbh_sat_l(B,S,z,A,R,o,L) →
    (∀ Y W y, entry_sat_l(Y,y,L) → entry_sat_l(W,y,L) → Formula.satisfies_extensionalEq_iff_eq(Y,W)) →
    panel_sat_l(A,R,o,J,F) → trials_sat_l(w,J,I,H) → FilterZF.maximal_sat_d(I,H) →
    Samples.positive_sat_l(w,A,o,H,F) → exhaust_sat_l(w,B,S,z,L,H,F) →
    (∀ x r, entry_sat_l(x,r,P) → x ∈ A ∧ balanced_sat_l(w,B,z,L,H,F,x,r)) →
    forcesCoupled_sat_l(D,V,b,w,B,A,R,o,L,P)⟫

theoremₛ disintegrate_in_model (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    Disintegrate_d pairs := by
  intro w D V b B S z A R o L J I H F P hw ord hb top reg alg big emb mono
    pan tr ultra positive exhaust want
  obtain_dep ⟨g,ng⟩ := gname_exists_l zf hb
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf hb L
  obtain_dep ⟨u,cu,nu,_⟩ := zf_check_l M zf hb o
  obtain_dep ⟨r,cr,nr,_⟩ := zf_check_l M zf hb R
  obtain_dep ⟨a,ca,na,_⟩ := zf_check_l M zf hb A
  obtain_dep ⟨h,ch,nh,_⟩ := zf_check_l M zf hb B
  obtain_dep ⟨k,ck,nk,_⟩ := zf_check_l M zf hb w
  obtain_dep ⟨t,ct,nt,_⟩ := zf_check_l M zf hb P
  refine ⟨g,l,u,r,a,h,k,t,ng,cl,cu,cr,ca,ch,ck,ct,?_⟩
  intro p hp nz
  apply forces_countable_l ord zf enum onto coupled_m coupled_m_freeClosed _
    (Fin.cases ng.1 (Fin.cases nl (Fin.cases nu (Fin.cases nr (Fin.cases na (Fin.cases nh (Fin.cases nk (Fin.cases nt (fun i => i.elim0))))))))) hp nz
  intro Ω gen gp ξ val
  have gt := gen.upward _ _ gp hb (top p hp)
  have ez := preserves_zfc_l ord Z gen
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gen gt
  have trace := gname_value_l zf ord gen ng (val 0) e chk
  have el : ξ.bound 1 = e L := qval_unique_l (val 1) (chk L l cl)
  have eu : ξ.bound 2 = e o := qval_unique_l (val 2) (chk o u cu)
  have er : ξ.bound 3 = e R := qval_unique_l (val 3) (chk R r cr)
  have ea : ξ.bound 4 = e A := qval_unique_l (val 4) (chk A a ca)
  have eh : ξ.bound 5 = e B := qval_unique_l (val 5) (chk B h ch)
  have ek : ξ.bound 6 = e w := qval_unique_l (val 6) (chk w k ck)
  have et : ξ.bound 7 = e P := qval_unique_l (val 7) (chk P t ct)
  let N := extension_l M zf D V D Ω
  let pair := kpair_interpretation_l N ez.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
  apply (coupled_sat_l pair ez.1 (ZFC.models_zf_l ez) ξ).mpr
  change Coupled_d pair (ξ.bound 0) (ξ.bound 1) (ξ.bound 2) (ξ.bound 3)
    (ξ.bound 4) (ξ.bound 5) (ξ.bound 6) (ξ.bound 7)
  rw [el,eu,er,ea,eh,ek,et]
  exact couple Z ord reg alg big emb mono ez e inj full gen trace hw pan tr ultra positive exhaust want

def disintegrate : Sentence := ⟨disintegrate_m,disintegrate_m_freeClosed⟩

theoremₛ derives_disintegrate : Derives ZFC disintegrate := by
  apply Values.derive_on_countable_grounds
  intro N z enum onto η
  let I₀ := kpair_interpretation_l N z.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l z)))
  exact (disintegrate_sat_l I₀ z.1 (ZFC.models_zf_l z) η).mpr (disintegrate_in_model z enum onto)

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
