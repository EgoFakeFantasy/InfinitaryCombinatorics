import Formalizations.UniversalNull.NamedPrices
import Formalizations.UniversalNull.SectionExtension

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

/- The state requirement for a square. The bottom map is L, the top map is I.
Projection identities are separate, so the same statement applies to dense presentations. -/
variable (M : Structure.{u}) in
set_predicate StateSquare_d / stateSquare_m (w D V b C S f U T c X R h L I) in M :=
  ⟪∀ t, namedRate_sat_l(w,D,V,b,C,S,f,t) →
    ∃ v u, nmap_sat_l(L,t,v) ∧ namedRate_sat_l(w,U,T,c,X,R,h,u) ∧
      namedAgreement_sat_l(U,T,c,v,I,u)⟫

include od oc pr hb top in
theoremₛ fa_of_square (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ou : Cond_order_d M U T U) (ox : Cond_order_d M X R X)
    (ph : Projection_d pairs X R U T h) (hc : M.mem c U)
    (high : ∀ p, M.mem p U → ent p c T) (a : Fa_d pairs w D V b C S f)
    (sq : StateSquare_d M w D V b C S f U T c X R h L I) : Fa_d pairs w U T c X R h := by
  obtain_dep ⟨t,nt⟩ := (named_prices Z od oc pr hb top enum onto).mp a
  obtain_dep ⟨_,u,_,nu,_⟩ := sq t nt
  exact (named_prices Z ou ox ph hc high enum onto).mpr ⟨u,nu⟩

include od hb top gen in
theoremₛ name_at (nr : NamedRate_d M w D V b C S f t)
    (e : M.Domain → (atD Ω).Domain) (chk : chkD Ω e) (inj : Function.Injective e)
    (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ p, M.mem p x ∧ e p = y)
    {H' : (atD Ω).Domain} (vh : valD Ω t H') :
    ∃ X, (∀ y, (atD Ω).mem y X ↔ ∃ p, M.mem p C ∧ Accepted M f Ω p ∧ e p = y) ∧
      RatedOn_d (interp (ezD gen)) (e w) X (e S) H' := by
  obtain_dep ⟨A,_,_,nm,_⟩ := nr.2.2
  obtain_dep ⟨X,vx⟩ := name_value_l (R := V) (z := D) (U := Ω) nm.1
  have src := rating_domain Z od gen hb e chk nr.2.1 nm vx
  exact ⟨X,src,read_rating Z od hb top nr _ gen e chk inj full X src _ vh⟩

theoremₛ square_by_choice (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (ou : Cond_order_d M U T U) (ph : Projection_d pairs X R U T h)
    (hc : M.mem c U) (high : ∀ p, M.mem p U → ent p c T)
    (fl : fn L D U)
    (rule : ∀ t v, NamedRate_d M w D V b C S f t → Nmap_d M L t v →
      CanExtend Z ou w c X R h v I) :
    StateSquare_d M w D V b C S f U T c X R h L I := by
  intro t nt
  obtain_dep ⟨v,tv⟩ := nmap_exists_l M zf L t
  have nv := nmap_name_l M zf (fun _ _ h => fl.output_mem_of_pairMember h) tv
  obtain_dep ⟨u,nu,ag⟩ := choose_rating Z ou ph hc high enum onto nv (rule _ _ nt tv)
  exact ⟨v,u,tv,nu,ag⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
