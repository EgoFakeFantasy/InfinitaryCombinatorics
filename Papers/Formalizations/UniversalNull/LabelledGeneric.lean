import Formalizations.UniversalNull.PrincipalLabelMap
import Formalizations.UniversalNull.PreparationFibres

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
open Insertion Forest
variable {Φ Ψ Λ : M.Domain} (oc : Cond_order_d M C K C)
variable (coding : OpensOn_d M C K u R Φ) (fw : fn W C u)
    (read : ∀ x a, ent x a W ↔ M.mem x C ∧ ∃ X, ent a X Φ ∧ Rpr_d C K C x X)

include Z oc coding fw read in
theoremₛ label_dense : Dmap_d C K C u R u W := by
  have r := principal_regular Z oc coding fw read (fun _ h => proper Z h)
  refine ⟨r.total,fun p y py => ⟨⟨(r.domain _ _ py).1,(r.domain _ _ py).2.1⟩,
    (r.domain _ _ py).2.2⟩,fw.1.2,r.mono,r.compat,?_⟩
  intro x hx _
  obtain_dep ⟨X,xx⟩ := coding.1 x hx
  obtain_dep ⟨_,op,p,px⟩ := coding.2.1 x X xx
  obtain_dep ⟨y,_,py⟩ := fw.2.2 _ (op.1 _ px).1
  exact ⟨p,y,py,(below_label coding read py xx).mpr px⟩

variable (dense : Dmap_d C K C e J e W) (ord : Cond_order_d M e J e)
    {Δ : M.Domain → Prop} (gen : Generic_d M e J e Δ)
local_alias "pulled" => Pull_generic_d M W Δ
local_alias "E₀" => extension_l M zf C K C pulled
local_alias "E₁" => extension_l M zf e J e Δ

include Z oc dense ord gen in
theoremₛ label_generic (gb : Δ b) (ι : M.Domain → (E₁).Domain)
    (check : ∀ x t, Check_d M b x t → Qval_d M e J e Δ t (ι x)) :
    Generic_d M C K C pulled ∧ Miso_over_d E₀ E₁ (Gval_d M C K C pulled) (fun x y => ι x = y) := by
  have reg := dense.regular_l ord
  have hit := reg.dense_hit_l zf ord gen gb (fun _ h => dense.dense _ h.1 h.2.1)
  have g := reg_generic_l oc ord zf reg gen hit
  obtain_dep ⟨f,val,map,inj,onto⟩ := dense.extension_l zf oc ord gen
  obtain_dep ⟨r,y,ry,gy⟩ := hit
  obtain_dep ⟨j,chk,_,_⟩ := check_map_l oc zf g (show pulled r from ⟨y,ry,gy⟩)
  refine ⟨g,f,map,inj,onto,?_⟩
  intro a x
  obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf (dense.domain _ _ ry).1.1 a
  obtain_dep ⟨t,ct,_⟩ := zf_check_l M zf (dense.domain _ _ ry).2.1 a
  have single : ∀ q, ent r q W ↔ q = y := fun q =>
    ⟨fun rq => dense.functional _ _ _ rq ry,fun h => h.symm ▸ ry⟩
  have eq := qval_unique_l (val _ _ _ (chk _ _ cs) (nmap_check_l zf single cs ct))
    (check_map_change_l ord zf gen gb gy ι check _ _ ct)
  exact (gval_check_map_l oc zf g ⟨y,ry,gy⟩ j chk _ _).trans
    ⟨fun h => eq.symm.trans (congrArg f h),fun h => inj (eq.trans h)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
