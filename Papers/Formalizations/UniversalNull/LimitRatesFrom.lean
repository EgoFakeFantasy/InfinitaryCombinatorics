import Formalizations.UniversalNull.LimitRestriction
import Formalizations.UniversalNull.PricedRestriction
import Formalizations.UniversalNull.MappedRates
import Formalizations.UniversalNull.MaskedOrder
import Formalizations.UniversalNull.OldRestriction

/-! Read an early state name in the final lower generic extension. Recompletion accounts for new regular opens before the finite tests are used. -/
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
variable (ou : Cond_order_d M U T U) (right : Projection_d pairs U T D V g)
    (sec : Section_d pairs U T D V g L) (hc : M.mem c U) (high : ∀ u, M.mem u U → ent u c T)
variable (ph : Projection_d pairs X R U T h)
    (pa : Projection_d pairs X R C S a) (up : Section_d pairs X R C S a I)
    (square : ∀ p x i j, ent p x I → ent p i f → ent x j h → ent i j L)
    {Ξ : M.Domain → Prop} (gg : Generic_d M U T U Ξ)
local_alias "slice" => projected M D V g Ξ
local_alias "atU" => extension_l M zf U T U Ξ
local_alias "zu" => preserves_zfc_l ou Z gg
variable (e : M.Domain → (atU).Domain)
    (chk : ∀ x s, Check_d M c x s → Qval_d M U T U Ξ s (e x))
    (inj : Function.Injective e)
    (full : ∀ x v, (atU).mem v (e x) ↔ ∃ p, M.mem p x ∧ e p = v)
    {Q' R' : (atU).Domain}
    (dst : ∀ y, (atU).mem y Q' ↔ ∃ x, M.mem x X ∧ Accepted M h Ξ x ∧ e x = y)
    (oq : ∀ x y, (atU).mem (e x) Q' → (atU).mem (e y) Q' →
      (Entry_d (atU) (e x) (e y) R' ↔ ent x y R))
local_alias "ut" => interp zu
local_alias "edgeU" => Entry_d (atU)

include hw od oc pr hb top ou right sec hc high ph pa up square gg chk inj full dst oq in
theoremₛ limit_rates_from (nt : NamedRate_d M w D V b C S f t) (tv : Nmap_d M L t v)
    {H' : (atU).Domain} (vh : Qval_d M U T U Ξ v H') :
    RatesFrom_d ut (e w) Q' R' (e I) H' ∧
      ∀ x, Accepted M h Ξ x → ∀ p, ent p x I → ∃ r, edgeU (e p) r H' := by
  have gs := project_generic Z od right gg
  obtain_dep ⟨i,gi⟩ := gg.inhabited
  have gc := gg.upward _ _ gi hc (high _ (gg.proper _ gi).1)
  have jz := preserves_zfc_l od Z gs
  obtain_dep ⟨j,cj,ji,all,m,mi,mf,same,vals⟩ :=
    section_extension Z od ou right hb top gg sec gc e chk
  obtain_dep ⟨H,vH⟩ := name_value_l (R := V) (z := D) (U := slice) nt.1
  obtain_dep ⟨Y,old,S₀,resY,oy,rate⟩ := name_at Z od gs hb top nt j cj ji all vH
  have src y : (atU).mem y (m Y) ↔ ∃ p, M.mem p C ∧ Accepted M f slice p ∧ e p = y := by
    refine (mf _ _).trans ⟨?_,?_⟩
    · rintro ⟨x,hx,rfl⟩
      obtain_dep ⟨p,hp,ap,rfl⟩ := (old _).mp hx
      exact ⟨p,hp,ap,(same _).symm⟩
    rintro ⟨p,hp,ap,rfl⟩
    exact ⟨j p,(old _).mpr ⟨p,hp,ap,rfl⟩,same _⟩
  have res := transfer_restriction jz zu m mi mf resY
  rw [same S] at res
  obtain_dep ⟨F,ff,mon,cmp,read⟩ :=
    limit_restriction Z od oc pr ou sec ph pa up square gg e inj full dst oq src
      (mask_order Z zu e inj full res)
  have nat := image_omega_kp_l j ji all zf (ZF.modelsKP (ZFC.models_zf_l jz)) hw
  obtain_dep ⟨price,dom⟩ := priced_restriction jz nat zu m mi mf oy rate ff mon cmp read
  rw [same w] at price
  rw [qval_unique_l vh (vals _ _ _ vH tv)]
  refine ⟨price,?_⟩
  intro x ax p px
  exact (dom _).mp ((src _).mpr ⟨p,up.1.input_mem_of_pairMember px,
    (limit_live Z od pr sec ph up square gg px).mpr ax,rfl⟩)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
