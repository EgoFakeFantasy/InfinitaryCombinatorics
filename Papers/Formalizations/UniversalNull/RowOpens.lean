import Formalizations.UniversalNull.RowCriterion
import Formalizations.UniversalNull.LabelValues
import Formalizations.UniversalNull.PositiveGround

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
open Forest Insertion Samples
variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ou : Cond_order_d M U T U) (hb : M.mem b U) (top : ∀ u, M.mem u U → ent u b T)
    (oc : Cond_order_d M C S C) (hc : M.mem c C) (high : ∀ x, M.mem x C → ent x c S)
    (reg : Regular_d M U T B V z) (alg : BooleanZF.Cba_d pairs B V z)
    (ro : Regular_d M C S A R z) (big : BooleanZF.Cba_d pairs A R z)
    (rows : ClosedRows_d M U T C S H)
    (img : SampleImage_d zf U T b C S c B V A R z H F Q t L Y)
    (law : ∀ u i, ent u i k → Rpr_d U T U u i)
    (rule : ∀ x a, ent x a h → Rpr_d C S C x a)

include ou hb top oc hc high ro big rows img in
theoremₛ hit_row_image {Ξ : M.Domain → Prop} (gg : Generic_d M C S C Ξ)
    (ui : Rpr_d U T U u i) (iw : ent i W L) :
    (∃ x, Ξ x ∧ M.mem x W) ↔ ∃ x, Ξ x ∧ ent u x H := by
  obtain ⟨occ,_,_,_,_,name,gn,_,graph,_⟩ := img
  have gu := occurrence_generic Z ou hb top oc ro big occ gg
  have hu := (ui.1.1 _ ui.2.1).1
  have pr := ropen_condition_hit_l zf ou hu (proper Z hu) ui.2.1 ui.2.2 gu
  have dom p x (px : ent p x H) := (rows.2.1 _ _ px).1
  rw [truth_of_occurrence Z oc hc high dom name gn.1 ((graph _ _).mp iw).2 gg]
  constructor
  · rintro ⟨v,vi,x,gx,vx⟩
    exact (pr.mp ⟨v,⟨(ui.1.1 _ vi).1,x,gx,vx⟩,vi⟩).2
  exact fun h => ⟨u,ui.2.1,h⟩

include enum onto ou hb top oc hc high ro big rows img in
theoremₛ image_compatible (ui : Rpr_d U T U u i) (iw : ent i W L)
    (xa : Rpr_d C S C x a) :
    (∃ y, ent y x S ∧ ent u y H) ↔ Cmp_d M A R z a W := by
  have hw := img.2.2.2.2.2.2.2.1.function.output_mem_of_pairMember iw
  have hx := (xa.1.1 _ xa.2.1).1
  constructor
  · rintro ⟨y,yx,uy⟩
    have hy := (rows.2.1 _ _ uy).2
    obtain_dep ⟨Ξ,gg,gy⟩ := internal_generic_l oc enum onto hy (proper Z hy)
    exact ropen_hit_cmp_l zf ro.1 ro.2.2 big.toBoolean_d ro.2.1 gg ((ro.1 _).mpr xa.1) hw
      ⟨x,gg.upward _ _ gy hx yx,xa.2.1⟩
      ((hit_row_image Z ou hb top oc hc high ro big rows img gg ui iw).mpr ⟨y,gy,uy⟩)
  rintro ⟨X,hx',xw⟩
  obtain_dep ⟨y,hy⟩ := nonempty_open Z ro hx'.2.1
  have ya := ((ro.2.2 _ _).mp hx'.2.2).2.2 y hy
  have yw := ((ro.2.2 _ _).mp xw).2.2 y hy
  obtain_dep ⟨Ξ,gg,gy⟩ := internal_generic_l oc enum onto (xa.1.1 _ ya).1 (xa.1.1 _ ya).2
  have gx := (ropen_condition_hit_l zf oc hx (proper Z hx) xa.2.1 xa.2.2 gg).mp ⟨y,gy,ya⟩
  obtain_dep ⟨v,gv,uv⟩ := (hit_row_image Z ou hb top oc hc high ro big rows img gg ui iw).mp ⟨y,gy,yw⟩
  obtain_dep ⟨r,gr,rx,rv⟩ := gg.directed _ _ gx gv
  exact ⟨r,rx,rows.2.2 _ _ _ (gg.proper _ gr).1 rv uv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
