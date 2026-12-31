import Formalizations.UniversalNull.ColumnTrace
import Formalizations.UniversalNull.CheckedFloor
import Formalizations.UniversalNull.SectionView
import Formalizations.UniversalNull.ActualCharge
import Formalizations.UniversalNull.PayDecisions

/-! Every nonzero event of the two-step random extension has a positive joint conditional price below some condition of the original base. -/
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
open Forest Insertion Samples.Disintegration RandomInput
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
variable {Q₂ u₂ Z₁ L₁ O₁ Ω φ κ : M.Domain}
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (table₂ : ActualTable_d zf w I J b₂ W₂ t₂ A₂ T₂ D₂ F₂ z V₂ K₂ Q₂ X₂)
    (cols : PriceColumns_d pairs D V z I J K₂ H₂ z D₂ V₂ F₂ Φ₂ δ j)
open Prefix Compression
variable (na : NamedCharge_d M w B R b D V z a)
    (ta : TruthDigits_d M w B R b a D K X)
    (nv : NamedCharge_d M w B R b K₂ H₂ z v)
    (pass : ∀ U d, ent U d δ → ∀ p, M.mem p B →
      (ChargeAt_d M B R b v U p ↔ ChargeAt_d M B R b a d p))
    (nu : NamedCharge_d M w B R b D₂ V₂ z u)
    (view : SectionView Z stage.1 w b K₂ H₂ z X₂ v u)

include hw py onto stage₂ table₂ in
theoremₛ actual_floor (hx : M.mem x D₂) (ne : x ≠ z) :
    ∃ U, M.mem U K₂ ∧ U ≠ z ∧ MarkFloor_d M w X₂ x U := by
  obtain_dep ⟨m,hm,i,hi,pos,U,mx,nz⟩ := actual_live Z enum onto stage₂ table₂ _ hx ne
  obtain_dep ⟨t',nt,truth,_⟩ := actual_charge Z hw py stage₂ table₂ enum onto
  obtain_dep ⟨ord,hb,top,reg,_⟩ := stage₂
  have hu := mark_mem truth.1 hx hm hi mx
  refine ⟨U,hu,nz,m,hm,?_⟩
  rintro l hl Y my ⟨p,pu,py⟩
  have hp := (((reg.1 _).mp hu).1 _ pu).1
  obtain_dep ⟨Γ,gs,gp⟩ := internal_generic_l ord enum onto hp (proper Z hp)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l ord zf gs (gs.upward _ _ gp hb (top _ hp))
  obtain_dep ⟨v,vv⟩ := name_value_l (R := J) (z := I) (U := Γ) nt.1
  have charge := read_charge Z ord gs hb top e chk nt vv
  obtain_dep ⟨r,xr,mi⟩ := (read_true_digit Z ord gs hb top truth e chk inj all vv hx hm hi mx).mpr ⟨p,gp,pu⟩
  obtain_dep ⟨s,xs,ml⟩ := (read_true_digit Z ord gs hb top truth e chk inj all vv hx hm hl my).mpr ⟨p,gp,py⟩
  obtain rfl := charge.1.choose_spec.2.1.2 _ _ _ xs xr
  exact inj ((charge.2.1 _ _ xr).1.1.1.2 _ _ _ mi ml) ▸ pos

include hw py onto stage part stage₂ table table₂ cols na ta nv pass nu view in
theoremₛ joint_positive (hx : M.mem x D₂) (ne : x ≠ z) :
    ∃ p, M.mem p B ∧ ChargeAt_d M B R b u x p := by
  obtain_dep ⟨U,hu,nz,floor⟩ := actual_floor Z hw py enum onto stage₂ table₂ hx ne
  have st := stage
  obtain_dep ⟨ord,hb,top,reg,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := st
  have base := stage₂.2.2.2.1
  obtain_dep ⟨d,hd,ud⟩ := cols.1.function.2.2 _ hu
  obtain_dep ⟨q,qu⟩ := nonempty_open Z base nz
  obtain ⟨qi,qd⟩ := (price_principal Z ba part base cols ud q).mp qu
  obtain ⟨qb,qz⟩ := (part.1 _).mp qi
  have dz : d ≠ z := fun eq => qz (ba.order.antisymm _ _ qb ba.bot_mem (eq ▸ qd) (ba.bot_le _ qb))
  obtain_dep ⟨p,hp,paid⟩ := mark_payment Z ord reg enum onto hb top na ta
    (actual_live Z enum onto stage table) hd dz
  refine ⟨p,hp,(must_hit Z ord hb top enum onto nu.1 hp).mpr ?_⟩
  intro Γ gs gp e chk inj all H hH
  obtain_dep ⟨K',vK⟩ := name_value_l (R := R) (z := B) (U := Γ) nv.1
  have zz := preserves_zfc_l ord Z gs
  have nat := image_omega_kp_l e inj all zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
  exact checked_floor_price Z zz e inj all nat base (read_charge Z ord gs hb top e chk nv vK)
    (read_charge Z ord gs hb top e chk nu hH) (view Γ gs e chk inj all _ _ vK hH) floor hx
    ((charge_hit_truth Z ord gs hb e chk U vK).mp ⟨p,gp,(pass _ _ ud _ hp).mpr paid⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
