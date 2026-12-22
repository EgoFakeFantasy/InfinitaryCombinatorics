import Formalizations.UniversalNull.FibrePrice
import Formalizations.UniversalNull.QuotientDomain
import Formalizations.UniversalNull.QuotientExtension

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Forest Insertion
variable (od : Cond_order_d M D V D) (oc : Cond_order_d M C S C)
    (pr : Projection_d pairs C S D V f)
    {Ω : M.Domain → Prop} (gen : Generic_d M D V D Ω)
open Samples Samples.Pricing
variable (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b V)
local_alias "atD" => extension_l M zf D V D
local_alias "interp" => fun {N₁ : Structure.{u}} (zz : N₁.Models ZFC) =>
  kpair_interpretation_l N₁ zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

/- Each presentation of the two regular open algebras is allowed.
Existence of such presentations is supplied separately by completion. -/
variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate Fa_d / fa_m (w D V b C S f) in M using I₀ :=
  ⟪∀ B T z A R L U, Forest.regular_sat_l(D,V,B,T,z) → BooleanZF.cba_sat_l(B,T,z) →
    Forest.regular_sat_l(C,S,A,R,z) → BooleanZF.cba_sat_l(A,R,z) →
    embedding_sat_l(C,f,B,T,z,A,R,L,U) → forcesQuotient_sat_l(D,V,b,w,B,A,R,z,L)⟫

def Pays (w b C S f : M.Domain) : Prop :=
  ∀ Ω, ∀ g : Generic_d M D V D Ω,
  ∀ e : M.Domain → (atD Ω).Domain, (∀ x t, Check_d M b x t → Qval_d M D V D Ω t (e x)) →
    Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ Γ, (∀ y, (atD Ω).mem y Γ ↔ ∃ p, Ω p ∧ e p = y) →
    ∃ P' S', (∀ y, (atD Ω).mem y P' ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = y) ∧
      (∀ p q, (atD Ω).mem (e p) P' → (atD Ω).mem (e q) P' →
        (Entry_d (atD Ω) (e p) (e q) S' ↔ ent p q S)) ∧
      Cond_order_d (atD Ω) P' S' P' ∧ OrderPrice_d (interp (preserves_zfc_l od Z g)) (e w) P' S'

include oc pr hb top in
theoremₛ force_paid (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (pay : Pays Z od w b C S f) : Fa_d pairs w D V b C S f := by
  intro B T z A R L U reg alg ro big emb
  obtain_dep ⟨g,ng⟩ := gname_exists_l zf hb
  obtain_dep ⟨l,cl,_⟩ := zf_check_l M zf hb L
  obtain_dep ⟨u,cu,_⟩ := zf_check_l M zf hb z
  obtain_dep ⟨r,cr,_⟩ := zf_check_l M zf hb R
  obtain_dep ⟨a,ca,_⟩ := zf_check_l M zf hb A
  obtain_dep ⟨h,ch,_⟩ := zf_check_l M zf hb B
  obtain_dep ⟨k,ck,_⟩ := zf_check_l M zf hb w
  refine ⟨g,l,u,r,a,h,k,ng,cl,cu,cr,ca,ch,ck,?_⟩
  let ρ : Env M 7 := ⟨Surface.sp_cons g (Surface.sp_cons l (Surface.sp_cons u (Surface.sp_cons r (Surface.sp_cons a (Surface.sp_cons h (Surface.sp_cons k (Fin.elim0))))))),fun _ => D⟩
  have name {x s} (c : Check_d M b x s) := check_name_l M (check_range_l M zf) hb c
  have names : ∀ i, Name_d M D (ρ.bound i) :=
    Fin.cases ng.1 (Fin.cases (name cl) (Fin.cases (name cu) (Fin.cases (name cr) (Fin.cases (name ca) (Fin.cases (name ch) (Fin.cases (name ck) (fun i => i.elim0)))))))
  intro p hp nz
  apply forces_countable_l od zf enum onto quotientPrice_m quotientPrice_m_freeClosed ρ names hp nz
  intro Ω gs gp ξ val
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (top _ hp))
  have ez := preserves_zfc_l od Z gs
  have trace := gname_value_l zf od gs ng (val 0) e chk
  obtain_dep ⟨P',S',src,op,small,price⟩ := pay _ gs e chk inj full _ trace
  apply (quotientPrice_sat_l (interp ez) ez.1 (ZFC.models_zf_l ez) ξ).mpr
  change QuotientPrice_d (interp ez) (ξ.bound 0) (ξ.bound 1) (ξ.bound 2) (ξ.bound 3)
    (ξ.bound 4) (ξ.bound 5) (ξ.bound 6)
  have el : ξ.bound 1 = e L := qval_unique_l (val 1) (chk L l cl)
  have eu : ξ.bound 2 = e z := qval_unique_l (val 2) (chk z u cu)
  have er : ξ.bound 3 = e R := qval_unique_l (val 3) (chk R r cr)
  have ea : ξ.bound 4 = e A := qval_unique_l (val 4) (chk A a ca)
  have eh : ξ.bound 5 = e B := qval_unique_l (val 5) (chk B h ch)
  have ek : ξ.bound 6 = e w := qval_unique_l (val 6) (chk w k ck)
  rw [el,eu,er,ea,eh,ek]
  exact (fibre_price Z od oc pr gs reg alg ro big emb e inj ez full trace src op small).mp price

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
