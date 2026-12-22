import Formalizations.UniversalNull.MappedRates
import YesMetaZFC.Model.Forcing.Stage.NameMap.Composition

/-! Vertical composition of state-preserving squares. The middle name is chosen on the middle base, then transported by the next section. -/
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

include hw od hb top ou right sec hc high in
theoremₛ compose_assignments (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (oa : Cond_order_d M A J A) (next : Projection_d pairs A J U T k)
    (up : Section_d pairs A J U T k F) (ha : M.mem a A) (highA : ∀ p, M.mem p A → ent p a J)
    (nt : NamedRate_d M w D V b C S f t)
    (tv : Nmap_d M L t v) (nu : NamedRate_d M w U T c X R h u)
    (agree₁ : NamedAgreement_d M U T c v I u)
    (us : Nmap_d M F u s) (nr : NamedRate_d M w A J a B W j r)
    (agree₂ : NamedAgreement_d M A J a s G r)
    (bottom : Composite_d M L F H) (above : Composite_d M I G K) :
    ∃ l, Nmap_d M H t l ∧ NamedAgreement_d M A J a l K r := by
  obtain_dep ⟨l,vl⟩ := nmap_exists_l M zf F v
  have nl := nmap_name_l M zf (fun _ _ h => up.1.output_mem_of_pairMember h) vl
  have vu := mapped_unit Z hw od ou right hb top sec hc high nt.1 (named_unit Z od hb top nt) tv
  have lu := mapped_unit Z hw ou oa next hc high up ha highA agree₁.1 vu vl
  have su := mapped_unit Z hw ou oa next hc high up ha highA nu.1 (named_unit Z ou hc high nu) us
  have ru := named_unit Z oa ha highA nr
  have match₁ := mapped_agreement Z ou oa next hc high up ha highA agree₁ vl us
  have match₂ := read_agreement Z oa ha highA agree₂
  refine ⟨l,nmap_comp_l zf bottom tv vl,force_agreement Z oa ha highA enum onto nl nr.1 ?_⟩
  intro Ω gs e chk inj full Q₁ Q₃ v₁ v₃
  obtain_dep ⟨Q₂,v₂⟩ := name_value_l (R := J) (z := A) (U := Ω) agree₂.1
  have ez := preserves_zfc_l oa Z gs
  have hn := image_omega_kp_l e inj full zf (ZF.modelsKP (ZFC.models_zf_l ez)) hw
  exact agree_chain ez hn (match₁ _ gs e chk inj full _ _ v₁ v₂) (match₂ _ gs e chk inj full _ _ v₂ v₃)
    (transfer_composite Z ez e inj full above) (lu _ gs e chk inj full _ v₁)
    (su _ gs e chk inj full _ v₂) (ru _ gs e chk inj full _ v₃)

include hw od hb top ou right sec hc high in
theoremₛ square_chain (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (oa : Cond_order_d M A J A) (next : Projection_d pairs A J U T k)
    (up : Section_d pairs A J U T k F) (ha : M.mem a A) (highA : ∀ p, M.mem p A → ent p a J)
    (first : StateSquare_d M w D V b C S f U T c X R h L I)
    (second : StateSquare_d M w U T c X R h A J a B W j F G)
    (bottom : Composite_d M L F H) (above : Composite_d M I G K) :
    StateSquare_d M w D V b C S f A J a B W j H K := by
  intro t nt
  obtain_dep ⟨v,u,tv,nu,agree₁⟩ := first t nt
  obtain_dep ⟨s,r,us,nr,agree₂⟩ := second u nu
  obtain_dep ⟨l,tl,ok⟩ := compose_assignments Z hw od hb top ou right sec hc high enum onto
    oa next up ha highA nt tv nu agree₁ us nr agree₂ bottom above
  exact ⟨l,r,tl,nr,ok⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
