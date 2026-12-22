import Formalizations.UniversalNull.QuotientRatings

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
local_alias "valD" => Qval_d M D V D
local_alias "ezD" => preserves_zfc_l od Z
local_alias "chkD" => fun Ω (e : M.Domain → (atD Ω).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)

def AgreementView (M : Structure.{u}) (zf₀ : M.Models ZF) (D V b t L u : M.Domain) : Prop :=
  ∀ Ω, Generic_d M D V D Ω → ∀ e : M.Domain → (extension_l M zf₀ D V D Ω).Domain,
    (∀ x s, Check_d M b x s → Qval_d M D V D Ω s (e x)) →
    Function.Injective e →
    (∀ x y, (extension_l M zf₀ D V D Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ H K, Qval_d M D V D Ω t H → Qval_d M D V D Ω u K →
      Agrees_d (extension_l M zf₀ D V D Ω) H (e L) K

include od hb top in
theoremₛ read_agreement (a : NamedAgreement_d M D V b t L u) : AgreementView M zf D V b t L u := by
  obtain_dep ⟨_,_,l,cl,force⟩ := a
  intro Ω gs e chk _ _ H K vh vk
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  have gb := gs.upward _ _ gp hb (top _ (gs.proper _ gp).1)
  let ρ : Env M 3 := ⟨Surface.sp_cons u (Surface.sp_cons t (Surface.sp_cons l (Fin.elim0))),fun _ => D⟩
  let η : Env (atD Ω) 3 := ⟨Surface.sp_cons K (Surface.sp_cons H (Surface.sp_cons (e L) (Fin.elim0))),fun _ => H⟩
  have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vk (Fin.cases vh (Fin.cases (chk _ _ cl) (fun i => i.elim0)))
  have ok := (forcing_closed_truth_l zf od gs agreement_m agreement_m_freeClosed ρ η vals).mp
    ⟨b,gb,force b hb (gs.proper _ gb).2⟩
  exact (agreement_sat_l (atD Ω) (ezD gs).1 η).mp ok

include od hb top in
theoremₛ force_agreement (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (nt : Name_d M D t) (nu : Name_d M D u) (ok : AgreementView M zf D V b t L u) :
    NamedAgreement_d M D V b t L u := by
  obtain_dep ⟨l,cl,nl,_⟩ := zf_check_l M zf hb L
  refine ⟨nt,nu,l,cl,?_⟩
  let ρ : Env M 3 := ⟨Surface.sp_cons u (Surface.sp_cons t (Surface.sp_cons l (Fin.elim0))),fun _ => D⟩
  have names : ∀ i, Name_d M D (ρ.bound i) := Fin.cases nu (Fin.cases nt (Fin.cases nl (fun i => i.elim0)))
  intro p hp nz
  apply forces_countable_l od zf enum onto agreement_m agreement_m_freeClosed ρ names hp nz
  intro Ω gs gp η val
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gs (gs.upward _ _ gp hb (top _ hp))
  apply (agreement_sat_l (atD Ω) (ezD gs).1 η).mpr
  change Agrees_d (atD Ω) (η.bound 1) (η.bound 2) (η.bound 0)
  have el : η.bound 2 = e L := qval_unique_l (val 2) (chk _ _ cl)
  rw [el]
  exact ok _ gs e chk inj full _ _ (val 1) (val 0)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
