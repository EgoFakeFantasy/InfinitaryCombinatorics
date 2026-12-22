import Formalizations.UniversalNull.MarkedRows
import Formalizations.UniversalNull.RowOpens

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

include enum onto ou hb top oc hc high ro big rows img in
theoremₛ marked_image {Λ} (marks : Marked_d M S H Λ) (uv : ent u v Λ)
    (ui : Rpr_d U T U u i) (va : Rpr_d C S C v a) (iw : ent i W L) : W = a := by
  have ow := (ro.1 _).mp (img.2.2.2.2.2.2.2.1.function.output_mem_of_pairMember iw)
  have hv := (va.1.1 _ va.2.1).1
  have mark := marks _ _ uv
  have same Γ (gg : Generic_d M C S C Γ) :
      (∃ x, Γ x ∧ M.mem x W) ↔ ∃ x, Γ x ∧ M.mem x a := by
    rw [hit_row_image Z ou hb top oc hc high ro big rows img gg ui iw,
      ropen_condition_hit_l zf oc hv (proper Z hv) va.2.1 va.2.2 gg]
    refine ⟨?_,fun gv => ⟨v,gv,mark.1⟩⟩
    rintro ⟨x,gx,ux⟩
    apply (gg.mem_iff_compatible_l zf oc hv).mpr
    intro q gq
    obtain_dep ⟨r,gr,rx,rq⟩ := gg.directed _ _ gx gq
    obtain_dep ⟨y,yr,yv,uy⟩ := mark.2 _ (rows.2.2 _ _ _ (gg.proper _ gr).1 rx ux)
    have hy := (rows.2.1 _ _ uy).2
    exact ⟨y,⟨hy,proper Z hy,oc.trans _ _ _ hy (gg.proper _ gr).1 (gg.proper _ gq).1 yr rq⟩,yv⟩
  have minimal : ∀ Y, Ropen_d C S C Y → M.mem c Y → M.MemberSubset C Y :=
    fun _ h cy x hx => h.2.1 c x hc ⟨hx,proper Z hx,high _ hx⟩ cy
  have le := ropen_countable_le_l zf oc enum onto hc (proper Z hc) hc minimal ow va.1
    (fun _ h => (ow.1 _ h).1) (fun Γ gg _ => (same Γ gg).mp)
  have ge := ropen_countable_le_l zf oc enum onto hc (proper Z hc) hc minimal va.1 ow
    (fun _ h => (va.1.1 _ h).1) (fun Γ gg _ => (same Γ gg).mpr)
  exact Z.1.eq_of_same_members _ _ fun x => ⟨le x,ge x⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
