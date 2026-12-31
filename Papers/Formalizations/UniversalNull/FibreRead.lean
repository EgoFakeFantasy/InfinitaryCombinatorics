import Formalizations.UniversalNull.FibreForcing
import Formalizations.UniversalNull.QuotientDomain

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

include oc pr gen hb top in
theoremₛ read_paid (fa : Fa_d pairs w D V b C S f)
    (e : M.Domain → (atD Ω).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M D V D Ω t (e x))
    (inj : Function.Injective e) (full : ∀ q v, (atD Ω).mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {P' S' : (atD Ω).Domain}
    (src : ∀ y, (atD Ω).mem y P' ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = y)
    (op : ∀ p q, (atD Ω).mem (e p) P' → (atD Ω).mem (e q) P' →
        (Entry_d (atD Ω) (e p) (e q) S' ↔ ent p q S))
    (small : Cond_order_d (atD Ω) P' S' P') :
    OrderPrice_d (interp (preserves_zfc_l od Z gen)) (e w) P' S' := by
  obtain_dep ⟨A,R,z,fam,empty,order,big⟩ := ropen_completion_l zf oc
  have ro : Regular_d M C S A R z := ⟨fam,empty,order⟩
  obtain_dep ⟨U,⟨B,T,L,reg,alg,emb⟩,_,_⟩ := complete_coordinate Z oc od pr ro big
  obtain_dep ⟨g,l,u,r,a,h,k,ng,cl,cu,cr,ca,ch,ck,force⟩ := fa _ _ _ _ _ _ _ reg alg ro big emb
  let ρ : Env M 7 := ⟨Surface.sp_cons g (Surface.sp_cons l (Surface.sp_cons u (Surface.sp_cons r (Surface.sp_cons a (Surface.sp_cons h (Surface.sp_cons k (Fin.elim0))))))),fun _ => D⟩
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) ng.1
  have trace := gname_value_l zf od gen ng vg e chk
  let η : Env (atD Ω) 7 := ⟨Surface.sp_cons Γ (Surface.sp_cons (e L) (Surface.sp_cons (e z) (Surface.sp_cons (e R) (Surface.sp_cons (e A) (Surface.sp_cons (e B) (Surface.sp_cons (e w) (Fin.elim0))))))),fun _ => Γ⟩
  have val : ∀ i, Qval_d M D V D Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vg (Fin.cases (chk _ _ cl) (Fin.cases (chk _ _ cu) (Fin.cases (chk _ _ cr) (Fin.cases (chk _ _ ca) (Fin.cases (chk _ _ ch) (Fin.cases (chk _ _ ck) (fun i => i.elim0)))))))
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp hb (top p (gen.proper _ gp).1)
  have ok := (forcing_closed_truth_l zf od gen quotientPrice_m quotientPrice_m_freeClosed
    ρ η val).mp ⟨b,gb,force b hb (gen.proper _ gb).2⟩
  have ez := preserves_zfc_l od Z gen
  exact (fibre_price Z od oc pr gen reg alg ro big emb e inj ez full trace src op small).mpr
    ((quotientPrice_sat_l (interp ez) ez.1 (ZFC.models_zf_l ez) η).mp ok)

include oc pr hb top in
theoremₛ pays_iff (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    Pays Z od w b C S f ↔ Fa_d pairs w D V b C S f := by
  refine ⟨force_paid Z od oc pr hb top enum onto,?_⟩
  intro fa Ω gen e chk inj full Γ trace
  have ez := preserves_zfc_l od Z gen
  obtain_dep ⟨P',read⟩ := quotient_domain Z ez e inj full trace C f
  obtain_dep ⟨S',small,op⟩ := quotient_order Z ez e inj full read oc
  exact ⟨P',S',read,op,small,read_paid Z od oc pr gen hb top fa e chk inj full read op small⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
