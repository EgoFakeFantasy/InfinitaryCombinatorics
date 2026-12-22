import Formalizations.UniversalNull.ForcedDisintegration
import Formalizations.UniversalNull.PriceOver
import Formalizations.UniversalNull.StateSquare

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
open Samples.Disintegration Samples.Mesh

include od gen hb top in
theoremₛ coupled_over (fc : ForcesCoupled_d M D V b w B A R o L P)
    {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (iso : Miso_over_d (atD Ω) N₁ (Gval_d M D V D Ω) (fun x y => ι x = y)) :
    ∃ Γ, (∀ v, N₁.mem v Γ ↔ ∃ p, Ω p ∧ ι p = v) ∧
      Coupled_d (interp Z') Γ (ι L) (ι o) (ι R) (ι A) (ι B) (ι w) (ι P) := by
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  have gb := gen.upward _ _ gp hb (top _ (gen.proper _ gp).1)
  obtain_dep ⟨e,chk,_,_⟩ := check_map_l od zf gen gb
  obtain_dep ⟨g,l,u,r,a,h,k,t,ng,cl,cu,cr,ca,ch,ck,ct,force⟩ := fc
  obtain_dep ⟨Γ,vg⟩ := name_value_l (R := V) (z := D) (U := Ω) ng.1
  have trace := gname_value_l zf od gen ng vg e chk
  obtain_dep ⟨m,rel,mi,mo,over⟩ := iso
  have same x : ι x = m (e x) := (over _ _).mp ((gval_check_map_l od zf gen gb e chk _ _).mpr rfl)
  refine ⟨m Γ,?_,?_⟩
  · intro y
    obtain_dep ⟨x,rfl⟩ := mo y
    refine (rel _ _).symm.trans ((trace x).trans ?_)
    exact exists_congr fun p => and_congr_right fun _ => by rw [same,mi.eq_iff]
  let ρ : Env M 8 := ⟨Surface.sp_cons g (Surface.sp_cons l (Surface.sp_cons u (Surface.sp_cons r (Surface.sp_cons a (Surface.sp_cons h (Surface.sp_cons k (Surface.sp_cons t (Fin.elim0)))))))),fun _ => D⟩
  let η : Env (atD Ω) 8 := ⟨Surface.sp_cons Γ (Surface.sp_cons (e L) (Surface.sp_cons (e o) (Surface.sp_cons (e R) (Surface.sp_cons (e A) (Surface.sp_cons (e B) (Surface.sp_cons (e w) (Surface.sp_cons (e P) (Fin.elim0)))))))),fun _ => Γ⟩
  have vals : ∀ i, valD Ω (ρ.bound i) (η.bound i) :=
    Fin.cases vg (Fin.cases (chk _ _ cl) (Fin.cases (chk _ _ cu) (Fin.cases (chk _ _ cr) (Fin.cases (chk _ _ ca) (Fin.cases (chk _ _ ch) (Fin.cases (chk _ _ ck) (Fin.cases (chk _ _ ct) (fun i => i.elim0))))))))
  have ok := (forcing_closed_truth_l zf od gen coupled_m coupled_m_freeClosed ρ η vals).mp
    ⟨b,gb,force b hb (gen.proper _ gb).2⟩
  rw [same L,same o,same R,same A,same B,same w,same P]
  exact (coupled_sat_l (interp Z') Z'.1 (ZFC.models_zf_l Z') (image_env_l m η)).mp
    ((formula_image_l m mo rel coupled_m η).mp ok)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
