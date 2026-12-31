import Formalizations.UniversalNull.AgreementClass
import Formalizations.UniversalNull.RectangleGenerators
import Formalizations.UniversalNull.SectionRectangle

/-! In every extension by the original base the iterated probability is invariant under interchanging the two random coordinates on the entire completion. -/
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
variable (sw : Cbh_d pairs D₂ V₂ z D₂ V₂ z s)
    (flip : ∀ x v i, ent x v g → ent x i j → ent v i s ∧ ent i v s)
    (view₂ : NamedCompositeView Z (D := B) (V := R) b u₂ s a₂)
    (other : NamedCharge_d M w B R b D₂ V₂ z a₂)
    (cont : ContinuousName Z stage.1 w b D₂ V₂ u₂)
local_alias "same" => PriceAgreement Z (D := B) (R := R) b u₂ a₂

include hw py onto bs stage part stage₂ table table₂ columns path na ta nt nu view sect sw flip view₂ in
theoremₛ rectangle_agreement (xv : ent x v g) (yi : ent y i j) (m : Meet_d pairs D₂ V₂ v i d) :
    same d := by
  intro Γ gs e chk inj all p q vp vq r s' dr ds
  have st := stage
  obtain_dep ⟨ord,hb,top,_⟩ := st
  have zz := preserves_zfc_l ord Z gs
  have nat := image_omega_kp_l e inj all zf (ZF.modelsKP (ZFC.models_zf_l zz)) hw
  obtain_dep ⟨a',va⟩ := name_value_l (R := R) (z := B) (U := Γ) na.1
  obtain_dep ⟨u',vu⟩ := name_value_l (R := R) (z := B) (U := Γ) nt.1
  have pa := read_charge Z ord gs hb top e chk na va
  have pu := read_charge Z ord gs hb top e chk nu vp
  have jt := columns.2.1
  have hx := path.1.function.input_mem_of_pairMember xv
  have hy := jt.function.input_mem_of_pairMember yi
  obtain_dep ⟨l,_,xl⟩ := pa.1.choose_spec.2.2.2 _ ((image_member_l e inj all).mpr hx)
  obtain_dep ⟨b',_,yb⟩ := pa.1.choose_spec.2.2.2 _ ((image_member_l e inj all).mpr hy)
  obtain_dep ⟨u,_,xu⟩ := jt.function.2.2 _ hx
  obtain_dep ⟨w,_,yw⟩ := path.1.function.2.2 _ hy
  obtain_dep ⟨c,_,dc⟩ := sw.function.2.2 _ m.1
  have new := meet_comm_d pairs (sw.meet _ _ _ _ _ _ (flip _ _ _ xv xu).1 (flip _ _ _ yw yi).2 dc m)
  have co := view₂ Γ gs e chk inj all p q vp vq
  obtain_dep ⟨c',dc',cs'⟩ := (co _ _).mp ds
  have fs := check_hom Z zz e inj all sw.toBh_d
  have eq := fs.function.1.2 _ _ _ dc' ((image_entry_iff_l e inj all (KP.exists_pair kp) zz.1 _ _ _).mp dc)
  have cs : Entry_d (extB Γ) (e c) s' p := eq ▸ cs'
  exact equal_products zz nat (pa.2.1 _ _ xl).1 (pa.2.1 _ _ yb).1 (pu.2.1 _ _ dr).1 (pu.2.1 _ _ cs).1
    (section_rectangle Z hw py enum onto bs stage part stage₂ table table₂ columns path na ta nt
      view sect xv yi m gs e chk inj all va vu vp xl yb dr)
    (section_rectangle Z hw py enum onto bs stage part stage₂ table table₂ columns path na ta nt
      view sect yw xu new gs e chk inj all va vu vp yb xl cs)

include hw py onto bs stage part stage₂ table table₂ columns path na ta nt nu view sect sw flip view₂
  other cont in
theoremₛ swap_agreement (hd : M.mem d D₂) : same d := by
  obtain_dep ⟨Q,sub,closed,gen,rect⟩ :=
    rectangle_generators Z hw py enum onto stage part stage₂ columns path
  have st := stage
  have st' := stage₂
  obtain_dep ⟨ord,hb,top,_⟩ := st
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_⟩ := st'
  have cont' := continuous_pull Z ba ord ba nu sw cont view₂
  refine from_generators Z hw ord enum onto hb top ba nu other cont cont' sub closed gen ?_ hd
  intro x hx
  obtain_dep ⟨_,_,_,_,xv,yi,m⟩ := rect x hx
  exact rectangle_agreement Z hw py enum onto bs stage part stage₂ table table₂ columns path
    na ta nt nu view sect sw flip view₂ xv yi m

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
