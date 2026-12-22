import Formalizations.UniversalNull.PartDigits
import Formalizations.UniversalNull.SwitchExpectation

/-! Read a name over the positive part directly on panels of the original complete algebra. -/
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

variable (tab : PartRead Z w D R b t A B T) (hx : M.mem x A) (pan : Panel_d pairs B S z J F)

include alg part ord hb top nt onto tab in
theoremₛ part_truth (reg : Forest.Regular_d M D R K H a) (hk : fn h B K)
    (raw : ∀ p X, ent p X h ↔ M.mem p B ∧ PrincipalPart_d M D S p X) :
    ∃ U, TruthDigits_d M w D R b t A K U ∧
      ∀ x, M.mem x A → ∀ n, M.mem n w → ∀ k, M.mem k w → ∀ X Y, Mark_d M T x n k X →
        ent X Y h → Mark_d M U x n k Y := by
  obtain_dep ⟨U,tu,move⟩ := mapped_marks Z tab.1 hk
  refine ⟨U,?_,fun x hx n hn k hk X Y mx xy => (move _ hx _ hn _ hk _).mpr ⟨X,mx,xy⟩⟩
  apply force_digits Z ord hb top enum onto tu _ nt
  intro Γ gs
  obtain_dep ⟨p,gp⟩ := gs.inhabited
  obtain_dep ⟨e,chk,full,inj⟩ := check_map_l ord zf gs (gs.upward _ _ gp hb (top _ (gs.proper _ gp).1))
  obtain_dep ⟨v,vv⟩ := name_value_l (R := R) (z := D) (U := Γ) nt.1
  have ch := read_charge Z ord gs hb top e chk nt vv
  obtain_dep ⟨G,code⟩ := code_charge (preserves_zfc_l ord Z gs) ch
  refine ⟨e,v,G,chk,inj,full,vv,code,?_⟩
  intro x hx r hr n hn k hkw Y mark
  obtain_dep ⟨X,mx,xy⟩ := (move _ hx _ hn _ hkw _).mp mark
  obtain ⟨xb,cut⟩ := (raw _ _).mp xy
  have test := tab.2 _ gs e chk inj full _ vv _ hx _ hn _ hkw _ mx
  have xr := (code _ ((image_member_l e inj full).mpr hx) _).mp hr
  constructor
  · rintro ⟨q,gq,qy⟩
    obtain ⟨qd,qx⟩ := (cut _).mp qy
    obtain ⟨qb,live⟩ := (part.1 _).mp qd
    have xd := (part.1 _).mpr ⟨xb,fun eq => live (alg.order.antisymm _ _ qb alg.bot_mem
      (eq ▸ qx) (alg.bot_le _ qb))⟩
    obtain_dep ⟨s,xs,nk⟩ := test.mpr (gs.upward _ _ gq xd ((part.2 _ _).mpr ⟨qd,xd,qx⟩))
    exact ch.1.choose_spec.2.1.2 _ _ _ xs xr ▸ nk
  intro nk
  have gx := test.mp ⟨r,xr,nk⟩
  exact ⟨X,gx,(cut _).mpr ⟨(gs.proper _ gx).1,alg.order.refl _ xb⟩⟩

include hw alg part ord hb top nt onto tab hx pan in
theoremₛ part_column : ∃ f, Column_d pairs w J F T x f := by
  obtain_dep ⟨K,H,a,fam,empty,rel,ba⟩ := ropen_completion_l zf ord
  have reg : Forest.Regular_d M D R K H a := ⟨fam,empty,rel⟩
  obtain_dep ⟨π,iso,raw,order⟩ := identify_part Z alg part reg
  obtainₛ δ,inv,rev := ⟪invₛ(π)⟫ via iso
  have back := ba.order_iso_l pairs alg.toBoolean_d inv
    (fun _ _ _ _ u v => order _ _ _ _ ((rev _ _).mp u) ((rev _ _).mp v))
  have first := alg.order_iso_l pairs ba.toBoolean_d iso
    (fun _ _ _ _ u v => (order _ _ _ _ u v).symm)
  obtain_dep ⟨U,truth,move⟩ := part_truth Z alg part ord hb top nt enum onto tab reg iso.1.1 raw
  obtain_dep ⟨G,big,pass⟩ := project_panel Z ba back pan
  obtain_dep ⟨f,col⟩ := column_exists Z enum onto ord hw reg ba truth.1 hx
    (truth_realizations Z ord reg hb top truth nt) big
  exact ⟨f,pull_mark_column Z truth first.toBh_d tab.1 hx (move _ hx) pan big
    (fun _ hj _ _ xy => (pass _ hj _ _ ((rev _ _).mpr xy)).symm) col⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
