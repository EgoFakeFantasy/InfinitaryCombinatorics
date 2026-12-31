import Formalizations.UniversalNull.ColumnDigit
import Formalizations.UniversalNull.ContinuousSection
import Formalizations.UniversalNull.RandomSwap
import Formalizations.UniversalNull.PriceColumns
import Formalizations.UniversalNull.CheckedBand

/-! Over the original generic, the two coordinate copies have independent prices on arbitrary old events. The full region used at precision m is the principal column of a condition deciding that digit. -/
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
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
open Prefix
variable (part₂ : PositivePart_d M D₂ V₂ z I₂ J₂)
open Samples.Pricing Samples.Average Samples.Mesh Samples.Disintegration Birth
variable {Q₂ X₃ u₂ a₂ Z₁ L₁ : M.Domain}
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (table₂ : ActualTable_d zf w I J b₂ W₂ t₂ A₂ T₂ D₂ F₂ z V₂ K₂ Q₂ X₂)
    (columns : PriceColumns_d pairs D V z I J K₂ H₂ z D₂ V₂ F₂ Φ₂ δ j)
    (path : InputPath_d pairs D V z Φ Ψ D₂ V₂ z Φ₂ Ψ₂ Φ g)
    (na : NamedCharge_d M w B R b D V z a)
    (ta : TruthDigits_d M w B R b a D K X)
    (nt : NamedCharge_d M w B R b K₂ H₂ z u)
    (nu : NamedCharge_d M w B R b D₂ V₂ z u₂)
    (view : NamedCompositeView Z (D := B) (V := R) b a δ u)
    (sect : SectionView Z stage.1 w b K₂ H₂ z X₂ u u₂)
local_alias "extB" => extension_l M zf B R B
local_alias "qv" => Qval_d M B R B
local_alias "exz" => preserves_zfc_l stage.1 Z
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "checkB" => fun Γ (e : M.Domain → (extB Γ).Domain) =>
  ∀ x s, Check_d M b x s → Qval_d M B R B Γ s (e x)

include hw py onto bs stage part stage₂ table table₂ columns path na ta nt view sect in
theoremₛ section_rectangle (xx : ent x v g) (yy : ent y i j) (meet : Meet_d pairs D₂ V₂ v i d)
    {Γ : M.Domain → Prop} (gs : Generic_d M B R B Γ)
    (e : M.Domain → (extB Γ).Domain) (chk : checkB Γ e)
    (inj : Function.Injective e) (all : ∀ X y, (extB Γ).mem y (e X) ↔ ∃ p, M.mem p X ∧ e p = y)
    {a' u' t' r' s' d' : (extB Γ).Domain} (va : qv Γ a a') (vu : qv Γ u u') (vt : qv Γ u₂ t')
    (xr : Entry_d (extB Γ) (e x) r' a') (ys : Entry_d (extB Γ) (e y) s' a')
    (dt : Entry_d (extB Γ) (e d) d' t') :
    ProductValue_d (ip (exz gs)) (e w) r' s' d' := by
  obtain_dep ⟨q,pq,sq⟩ := stage_columns_section Z stage bs part
  have same := projected_digits Z hw py enum onto stage stage₂ pq sq path table table₂
  have st := stage
  obtain_dep ⟨ord,hb,top,base,_,_,_,_,_,_,_,_,_,_,_,_,alg,_⟩ := st
  have st' := stage₂
  obtain_dep ⟨_,_,_,base₂,ba₂,_⟩ := st'
  have zz := preserves_zfc_l ord Z gs
  have nat := image_omega_kp_l e inj all zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
  have ca := read_charge Z ord gs hb top e chk na va
  have cu := read_charge Z ord gs hb top e chk nt vu
  have co := view Γ gs e chk inj all a' u' va vu
  have integral := sect Γ gs e chk inj all u' t' vu vt
  have edge := image_entry_iff_l e inj all (KP.exists_pair kp) zz.1
  obtain_dep ⟨Y,dy,iy⟩ := (columns.2.2.2.1 _ _).mp yy
  have hy := columns.1.function.input_mem_of_pairMember dy
  obtain_dep ⟨N,neg⟩ := ba₂.imp _ _ hy ba₂.bot_mem
  have cs := (co _ _).mpr ⟨_,(edge _ _ _).mp dy,ys⟩
  refine checked_band_price Z hw ba₂ zz e inj all nat base₂ cu integral hy neg cs
    (ca.2.1 _ _ xr).1 dt ?_
  intro m hm l hl ml
  have hx := path.1.function.input_mem_of_pairMember xx
  obtain_dep ⟨L,hL,mk,_⟩ := ta.1 _ hx _ hm _ hl
  obtain_dep ⟨p,gp,pl⟩ := (read_true_digit Z ord gs hb top ta e chk inj all va hx hm hl mk).mp ⟨r',xr,ml⟩
  obtain_dep ⟨h,hi,ph⟩ := sq.1.2.2 _ (gs.proper p gp).1
  obtain_dep ⟨U,rep,uh⟩ := columns.2.2.2.2.1 h hi
  have good := projected_local Z alg part base pq sq same xx hm hl mk hL pl ph rep
  obtain_dep ⟨M',mu,saw⟩ := column_digit Z stage table gs ph gp hm
  obtain_dep ⟨b',hh,mm⟩ := (read_true_digit Z ord gs hb top ta e chk inj all va
    ((part.1 h).mp hi).1 hm hm mu).mpr saw
  exact ⟨U,b',(co _ _).mpr ⟨_,(edge _ _ _).mp uh,hh⟩,mm,
    masked_band Z stage₂ table₂ enum onto (path.1.function.output_mem_of_pairMember xx) iy meet neg hm
      (columns.1.function.input_mem_of_pairMember uh) good⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
