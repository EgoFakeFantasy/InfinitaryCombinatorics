import Formalizations.UniversalNull.MaskedBand
import Formalizations.UniversalNull.AccurateColumns
import Formalizations.UniversalNull.RectangleMean

/-! The local digit condition on a masked event implies the product formula for every section integral, regardless of the representing panel. -/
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
open Samples Samples.Pricing Samples.Average Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
open Forest Insertion Samples.Disintegration RandomInput
variable (tr : Trials_d pairs w J I H) (ultra : FilterZF.Maximal_d (ℳ := M) I H)
    (pf : Profile_d pairs w J f) (pg : Profile_d pairs w J g) (ph : Profile_d pairs w J h)

theoremₛ close_band (a l : Mesh Z hw) (gap : DigitGap_d M a.val l.val) : Near l a 1 := by
  have bound (i j : Mesh Z hw) (h : ∀ d, M.mem d i.val → M.mem d j.val ∨ d = j.val) : i ≤ j+1 := by
    apply inc Z
    intro d hd
    exact (Mesh.succ j d).mpr ((h _ hd).imp_right fun e => by rw [e]; exact fun _ => Iff.rfl)
  exact ⟨bound _ _ gap.2,bound _ _ gap.1⟩

include hw in
theoremₛ band_price (op : OrderedOpens_d M S z)
    (cost : Charge_d pairs w B S z σ) (int : SectionIntegral_d pairs w B S z σ T f)
    (hy : M.mem Y B) (neg : Imp_d pairs B S Y z N) (ys : ent Y s σ)
    (hr : UnitReal_d pairs w r) (dt : ent d t f)
    (test : ∀ n : Mesh Z hw, ∃ U u, ent U u σ ∧ (∃ hu : UnitReal_d pairs w u, n ≤ digit hu n + 1) ∧
      MaskedBand_d M w T d n.val (digit hr n).val U Y N) : ProductValue_d pairs w r s t := by
  obtain_dep ⟨J,I,H,F,pan,tr,ultra,agree,cols⟩ := int
  obtain_dep ⟨h,col,mt⟩ := cols _ _ dt
  obtain_dep ⟨_,_,_,ff,lim⟩ := limits_exist Z hw ultra B F
  obtain_dep ⟨v,_,yv⟩ := ff.2.2 _ hy
  refine rectangle_mean Z hw tr ultra col.1 hr (cost.2.1 _ _ ys).1 mt (lim _ _ yv)
    (agree _ _ _ ys (lim _ _ yv)) ?_
  intro n
  obtain_dep ⟨U,u,uu,⟨hu,large⟩,band⟩ := test n
  obtain_dep ⟨b,_,ub⟩ := ff.2.2 _ (cost.1.choose_spec.2.input_mem_of_pairMember uu)
  refine ⟨U,u,b,lim _ _ ub,(agree _ _ _ uu (lim _ _ ub)).1,hu,large,?_⟩
  rintro j hj ⟨V,jv,uv⟩
  obtain_dep ⟨_,_,panel,states⟩ := pan
  have st := states _ _ jv
  have read := reading_at Z col hj jv
  obtain_dep ⟨W,wv,mk⟩ := (read.2 _ n.mem _ (digit read.1 n).mem).mp (digit_entry read.1 n)
  have ans := band _ (digit read.1 n).mem W mk
  constructor
  · rintro ⟨L,jl,yl⟩
    obtain rfl := panel.1.2 _ _ _ jl jv
    exact close_band Z hw _ _ (ans.1 (three_open_votes Z op st wv uv yl))
  intro no
  have nv := (st.2.2.2 _ hy _ neg).mpr (fun h => no ⟨V,jv,h⟩)
  obtain_dep ⟨p,pw,pn,_⟩ := three_open_votes Z op st wv nv nv
  exact mesh_zero Z (ans.2 ⟨p,pw,pn⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
