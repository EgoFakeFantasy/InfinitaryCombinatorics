import Formalizations.UniversalNull.ChooseRating
import Formalizations.UniversalNull.OldRestriction
import Formalizations.UniversalNull.FibreRead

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

include od oc pr hb top in
theoremₛ named_prices (enum : Nat → M.Domain) (onto : Function.Surjective enum) :
    Fa_d pairs w D V b C S f ↔ ∃ t, NamedRate_d M w D V b C S f t := by
  constructor
  · intro fa
    obtainₛ L,empty := ⟪∅[M]⟫
    obtain_dep ⟨t,_,nt,_⟩ := zf_check_l M zf hb L
    suffices CanExtend Z od w b C S f t L by
      obtain_dep ⟨u,rate,_⟩ := choose_rating Z od pr hb top enum onto nt this
      exact ⟨u,rate⟩
    intro Ω gs e chk inj full X src H _
    have ez := ezD gs
    have sub : (atD Ω).MemberSubset X (e C) := by
      intro y hy
      obtain_dep ⟨p,hp,_,rfl⟩ := (src y).mp hy
      exact (image_member_l e inj full).mpr hp
    obtain_dep ⟨R,res,ox⟩ := suborder ez (image_cond_order_l kp ez.1 e inj full oc) sub
    have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
    have op p q (hp : (atD Ω).mem (e p) X) (hq : (atD Ω).mem (e q) X) :
        Entry_d (atD Ω) (e p) (e q) R ↔ ent p q S :=
      (res _ _).trans ⟨fun h => (edge _ _ _).mpr h.2.2,fun h => ⟨hp,hq,(edge _ _ _).mp h⟩⟩
    obtain_dep ⟨K,rating⟩ := (rating_exists ez ox).mpr
      (read_paid Z od oc pr gs hb top fa e chk inj full src op ox)
    refine ⟨K,⟨R,res,ox,rating⟩,?_⟩
    rintro x y r ⟨v,_,hv⟩
    obtain_dep ⟨p,hp,_⟩ := (full _ _).mp hv
    exact (empty _ hp).elim
  rintro ⟨t,nr⟩
  apply force_paid Z od oc pr hb top enum onto
  intro Ω gs e chk inj full Γ trace
  have ez := ezD gs
  obtain_dep ⟨X,src⟩ := quotient_domain Z ez e inj full trace C f
  obtain_dep ⟨H,vh⟩ := name_value_l (R := V) (z := D) (U := Ω) nr.1
  obtain_dep ⟨R,res,ox,rating⟩ := read_rating Z od hb top nr _ gs e chk inj full _ src _ vh
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ez.1
  exact ⟨X,R,src,fun _ _ hp hq => (res _ _).trans
    ⟨fun h => (edge _ _ _).mpr h.2.2,fun h => ⟨hp,hq,(edge _ _ _).mp h⟩⟩,
    ox,(rating_exists ez ox).mp ⟨H,rating⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
