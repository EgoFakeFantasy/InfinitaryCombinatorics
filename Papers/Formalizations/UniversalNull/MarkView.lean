import Formalizations.UniversalNull.MarkedRows
import Formalizations.UniversalNull.PlanView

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
variable (ou : Cond_order_d M U T U) (pg : Projection_d pairs U T D V g)
    (nt : Name_d M D t) (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "liveC" => Accepted M f
local_alias "liveU" => Accepted M g
local_alias "sees" => HoldsRow M D V b t
variable (lift : Descends M D V b t U C f H)
variable (ok : ∀ Ω, Generic_d M D V D Ω → FibreRows M D V b t U T g C S f Ω)
variable {Λ : M.Domain}

def MarkView (b S t Λ : M.Domain) : Prop :=
  ∀ Ω, Generic_d M D V D Ω → ∀ e : M.Domain → (atD Ω).Domain, chkD Ω e →
    Function.Injective e → (∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y) →
    ∀ H, valD Ω t H → Marked_d (atD Ω) (e S) H (e Λ)

variable (mark : MarkView Z b S t Λ (D := D) (V := V))

include od gen hb top nt mark in
theoremₛ fibre_mark (uv : ent u v Λ) :
    sees Ω u v ∧ ∀ x, sees Ω u x → ∃ y, ent y x S ∧ ent y v S ∧ sees Ω u y := by
  obtain_dep ⟨i,gi⟩ := gen.inhabited
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l od zf gen (gen.upward _ _ gi hb (top _ (gen.proper _ gi).1))
  obtain_dep ⟨H',vt⟩ := name_value_l (R := V) (z := D) (U := Ω) nt
  have ez := ezD gen
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  have read := holds_row Z od gen e chk vt hb
  have force := mark _ gen e chk inj full _ vt _ _ ((edge _ _ _).mp uv)
  refine ⟨(read _ _).mpr force.1,?_⟩
  intro x ux
  obtain_dep ⟨y,yx,yv,uy⟩ := force.2 _ ((read _ _).mp ux)
  obtain_dep ⟨q,r,qr,rfl,eq⟩ := image_entry_pull_l kp ez.1 e inj full yx
  exact ⟨q,inj eq ▸ qr,(edge _ _ _).mpr yv,(read _ _).mpr uy⟩

include od oc pr hb top pg nt enum onto lift ok mark in
theoremₛ descend_marks : Marked_d M S H Λ := by
  intro u v uv
  obtain_dep ⟨Ξ,gg,_⟩ := internal_generic_l od enum onto hb (proper Z hb)
  obtain ⟨au,av⟩ := (ok _ gg).dom _ _ (fibre_mark Z od gg hb top nt mark uv).1
  have hv := live_mem Z pr av
  refine ⟨(lift _ _).mpr ⟨live_mem Z pg au,hv,fun _ gs _ => (fibre_mark Z od gs hb top nt mark uv).1⟩,?_⟩
  intro x ux
  obtain ⟨_,hx,read⟩ := (lift _ _).mp ux
  obtain_dep ⟨Ω,gen,ax⟩ := live_exists Z od pr enum onto hx
  obtain_dep ⟨y,yx,yv,uy⟩ := (fibre_mark Z od gen hb top nt mark uv).2 _ (read _ gen ax)
  obtain_dep ⟨r,ar,ry,ur⟩ := descend_refine Z pr gen pg lift ok uy
  have hy := live_mem Z pr ((ok _ gen).dom _ _ uy).2
  have hr := live_mem Z pr ar
  exact ⟨r,oc.trans _ _ _ hr hy hx ry yx,oc.trans _ _ _ hr hy hv ry yv,ur⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
