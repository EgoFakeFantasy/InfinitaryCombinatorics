import Formalizations.UniversalNull.LegSquare
import Formalizations.UniversalNull.CutAdjoints

/-! An exact copy of the smaller algebra suffices. Test equalities of projections on its whole image. -/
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
open Forest Insertion Samples BooleanZF Compression Support
variable {D' V' b' U' T' c' C' S' R' A' z' H' Q' g' f' : M.Domain}
variable (base : Cba_d pairs Q T z) (left : PositiveCarrier_d pairs Q T z D V b)
    (pr : CutAdjoint_d pairs C S D V f)
    (target : Cba_d pairs Q' T' z') (right : PositiveCarrier_d pairs Q' T' z' D' V' b')
    (pg : CutAdjoint_d pairs C' S' D' V' g)
    (low : ProjectSection_d pairs D' V' D V q L)
    (hi : ProjectSection_d pairs C' S' C S r I)
    (lift : ∀ x y, ent x y L → ent x y I)
    (surj : ∀ y, M.mem y D' → ∃ x, ent x y L)

include left target right low in
theoremₛ section_unit : ent b b' L := by
  obtain_dep ⟨x,hx,bx⟩ := low.2.1.2.2 b left.2.2.1
  have eq : x = b' := by
    refine cut_equal Z right target hx right.2.2.1 ?_
    intro d hd
    obtain_dep ⟨i,hi,di⟩ := low.1.1.2.2 _ right.2.2.1
    have le := (low.2.2.2 _ _ _ _ di bx).mpr (left.2.2.2 _ hi)
    have ord := part_order Z target (fun _ h => h) right.1
    exact ⟨fun xd => ord.trans _ _ _ right.2.2.1 hx hd le xd,
      fun bd => ord.trans _ _ _ hx right.2.2.1 hd (right.2.2.2 _ hx) bd⟩
  exact eq ▸ bx

include pr target right pg low hi lift surj in
theoremₛ carried_cut (xp : ent x p r) (pi : ent p i f) (xj : ent x j g) : ent i j L := by
  obtain_dep ⟨y,hy,iy⟩ := low.2.1.2.2 _ (pr.1.1.output_mem_of_pairMember pi)
  have eq : y = j := by
    refine cut_equal Z right target hy (pg.1.1.output_mem_of_pairMember xj) ?_
    intro d hd
    obtain_dep ⟨a,ad⟩ := surj _ hd
    exact (low.2.2.2 _ _ _ _ (low.2.2.1 _ _ iy) ad).trans
      ((cut_below Z pr pi (low.2.1.input_mem_of_pairMember ad)).symm.trans
        ((hi.2.2.2 _ _ _ _ xp (lift _ _ ad)).symm.trans (cut_below Z pg xj hd)))
  exact eq ▸ iy

include hw base left pr target right pg low hi lift surj in
theoremₛ carried_square (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (oc : Cond_order_d M C S C) (oc' : Cond_order_d M C' S' C')
    (hc : M.mem c C) (high : ∀ p, M.mem p C → ent p c S)
    (paid : Fa_d pairs w C S c C' S' r) :
    LimitFace_d pairs D V b C S f D' V' C' S' g L I ∧
    StateSquare_d M w D V b C S f D' V' b' C' S' g L I := by
  apply leg_square Z hw (part_order Z base (fun _ h => h) left.1) oc pr.1 left.2.2.1 left.2.2.2
    hc high (part_order Z target (fun _ h => h) right.1) right.2.2.1 right.2.2.2 oc' pg.1 low
    (section_unit Z left target right low) hi paid _ enum onto
  exact fun _ _ _ _ => carried_cut Z pr target right pg low hi lift surj

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
