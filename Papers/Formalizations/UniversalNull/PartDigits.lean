import Formalizations.UniversalNull.FlatDigit
import Formalizations.UniversalNull.SwitchedVotes
import Formalizations.UniversalNull.PositivePresentation

/-! Read digits of a name forced over positive elements directly as events in the original Boolean algebra. -/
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
open Prefix
variable (alg : Cba_d pairs B S z) (part : PositivePart_d M B S z D R)
    (ord : Cond_order_d M D R D)
    (hb : M.mem b D) (top : ∀ a, M.mem a D → ent a b R)
    (nt : NamedCharge_d M w D R b A E o t)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "atD" => extension_l M zf D R D

def PartRead (w D R b t A B T : M.Domain) : Prop :=
  Pricing.Table_d M w A B T ∧
  ∀ Γ, Generic_d M D R D Γ → ∀ ι : M.Domain → (atD Γ).Domain,
    (∀ x a, Check_d M b x a → Qval_d M D R D Γ a (ι x)) → Function.Injective ι →
    (∀ q v, (atD Γ).mem v (ι q) ↔ ∃ i, M.mem i q ∧ ι i = v) →
    ∀ u, Qval_d M D R D Γ t u → ∀ x, M.mem x A → ∀ n, M.mem n w → ∀ k, M.mem k w →
    ∀ Y, Mark_d M T x n k Y → (CostDigit (atD Γ) u (ι x) (ι n) (ι k) ↔ Γ Y)

include alg part ord hb top nt onto in
theoremₛ part_digits : ∃ T, PartRead Z w D R b t A B T := by
  obtain_dep ⟨K,H,a,fam,empty,rel,_⟩ := ropen_completion_l zf ord
  have reg : Forest.Regular_d M D R K H a := ⟨fam,empty,rel⟩
  obtain_dep ⟨π,iso,raw,_⟩ := identify_part Z alg part reg
  obtainₛ δ,inv,rev := ⟪invₛ(π)⟫ via iso
  obtain_dep ⟨T,tab,ds⟩ := state_digits Z ord hb top reg nt
  have truth := force_digits Z ord hb top enum onto tab ds nt
  obtain_dep ⟨Q,tq,mark⟩ := mapped_marks Z tab inv.1.1
  refine ⟨Q,tq,?_⟩
  intro Γ gs ι ck inj all u vu x hx n hn k hk Y my
  obtain_dep ⟨X,mx,xy⟩ := (mark _ hx _ hn _ hk _).mp my
  obtain ⟨hy,cut⟩ := (raw _ _).mp ((rev _ _).mp xy)
  apply (read_true_digit Z ord gs hb top truth ι ck inj all vu hx hn hk mx).trans
  constructor
  · rintro ⟨p,gp,px⟩
    obtain ⟨pd,py⟩ := (cut p).mp px
    obtain ⟨pb,live⟩ := (part.1 _).mp pd
    have yd := (part.1 _).mpr ⟨hy,fun eq => live (alg.order.antisymm _ _ pb alg.bot_mem
      (eq ▸ py) (alg.bot_le _ pb))⟩
    exact gs.upward _ _ gp yd ((part.2 _ _).mpr ⟨pd,yd,py⟩)
  exact fun gy => ⟨Y,gy,(cut _).mpr ⟨(gs.proper _ gy).1,alg.order.refl _ hy⟩⟩

include Z alg part ord hb top nt onto in
theoremₛ part_separate (read : PartRead Z w D R b t A B T) (hx : M.mem x A) :
    SeparateMarks_d M w B S z T x := by
  intro n hn k hk l hl X hX Y hY mx my d hd dx dy nz
  have dd := (part.1 _).mpr ⟨hd,nz⟩
  obtain_dep ⟨Γ,gs,gd⟩ := internal_generic_l ord enum onto dd (proper Z dd)
  obtain_dep ⟨ι,ck,all,inj⟩ := check_map_l ord zf gs (gs.upward _ _ gd hb (top _ dd))
  obtain_dep ⟨u,vu⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
  have val := read.2 Γ gs ι ck inj all u vu _ hx _ hn
  have gx : Γ X := by
    have xd := (part.1 _).mpr ⟨hX,fun eq => nz (alg.order.antisymm _ _ hd alg.bot_mem
      (eq ▸ dx) (alg.bot_le _ hd))⟩
    exact gs.upward _ _ gd xd ((part.2 _ _).mpr ⟨dd,xd,dx⟩)
  have gy : Γ Y := by
    have yd := (part.1 _).mpr ⟨hY,fun eq => nz (alg.order.antisymm _ _ hd alg.bot_mem
      (eq ▸ dy) (alg.bot_le _ hd))⟩
    exact gs.upward _ _ gd yd ((part.2 _ _).mpr ⟨dd,yd,dy⟩)
  have price := read_charge Z ord gs hb top ι ck nt vu
  obtain ⟨r,xr,nk⟩ := (val _ hk _ mx).mpr gx
  obtain ⟨s,xs,nl⟩ := (val _ hl _ my).mpr gy
  obtain rfl := price.1.choose_spec.2.1.2 _ _ _ xr xs
  exact inj ((price.2.1 _ _ xr).1.1.1.2 _ _ _ nk nl)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
