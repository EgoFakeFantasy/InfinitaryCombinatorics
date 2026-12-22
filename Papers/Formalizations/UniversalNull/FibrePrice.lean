import Formalizations.UniversalNull.FibrePrincipal
import Formalizations.UniversalNull.Disintegrated
import Formalizations.UniversalNull.OrderPrice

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
variable (reg : Regular_d M D V B T z) (alg : BooleanZF.Cba_d pairs B T z)
    (ro : Regular_d M C S A R z) (big : BooleanZF.Cba_d pairs A R z)
    (emb : Embedding_d pairs C f B T z A R L U)
    {N₁ : Structure.{u}} (e : M.Domain → N₁.Domain) (inj : Function.Injective e)
    (Z' : N₁.Models ZFC) (full : ∀ q v, N₁.mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    {Γ P' S' : N₁.Domain} (trace : ∀ y, N₁.mem y Γ ↔ ∃ i, Ω i ∧ e i = y)
    (src : ∀ p, N₁.mem p P' ↔ ∃ x, M.mem x C ∧ Accepted M f Ω x ∧ e x = p)
    (op : ∀ p q, N₁.mem (e p) P' → N₁.mem (e q) P' →
      (Entry_d N₁ (e p) (e q) S' ↔ ent p q S))
    (small : Cond_order_d N₁ P' S' P')
local_alias "tar" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l e inj full (KP.exists_pair kp) Z'.1
open Samples Samples.Pricing

include od oc pr gen reg alg ro big emb inj full trace src op small in
theoremₛ fibre_price :
    OrderPrice_d tar (e w) P' S' ↔ QuotientPrice_d tar Γ (e L) (e z) (e R) (e A) (e B) (e w) := by
  have ba := Birth.checked_algebra Z Z' e inj full big
  obtain_dep ⟨h,fh,law⟩ := principal_table Z oc ro
  have equiv Q' R' (quot : Quotient_d N₁ (e A) (e R) (e z) (e B) (e L) Γ Q')
      (res : Restricted_d N₁ Q' (e R) R') :
      OrderPrice_d tar (e w) P' S' ↔ OrderPrice_d tar (e w) Q' R' := by
    have upd : Cond_order_d N₁ Q' R' Q' := by
      have sub x (hx : N₁.mem x Q') := ((quot _).mp hx).1
      refine ⟨fun x hx => (res _ _).mpr ⟨hx,hx,ba.1 x (sub _ hx)⟩,?_,?_⟩
      · intro x y t hx hy ht xy yt
        exact (res _ _).mpr ⟨hx,ht,ba.2.1 x (sub _ hx) y (sub _ hy) t (sub _ ht)
          ((res _ _).mp xy).2.2 ((res _ _).mp yt).2.2⟩
      exact fun x _ bad => (proper Z' ((res _ _).mp bad).2.1 rfl).elim
    have live := quotient_read Z Z' e inj full trace quot
    obtain_dep ⟨g,map,_⟩ := fibre_principal Z od oc pr gen reg alg ro big emb e inj live Z' full
      src op (R' := R') (fun X Y hx hy =>
        (res _ _).trans ⟨fun h => (edge _ _ _).mpr h.2.2,fun h => ⟨hx,hy,(edge _ _ _).mp h⟩⟩)
      fh law
    exact price_by_dense Z' small upd map
  constructor
  · intro price
    obtain_dep ⟨Q',quot⟩ := Disintegration.quotient_exists Z' (e A) (e R) (e z) (e B) (e L) Γ
    obtain_dep ⟨R',res,_⟩ := restrict_order Z' ba (Q := Q') (fun x hx => ((quot _).mp hx).1)
    obtain_dep ⟨K,T',t,g,fam,cba,prob⟩ := (equiv _ _ quot res).mp price
    exact ⟨Q',R',K,T',t,g,quot,res,fam,cba,prob⟩
  rintro ⟨Q',R',K,T',t,g,quot,res,fam,cba,prob⟩
  exact (equiv _ _ quot res).mpr ⟨K,T',t,g,fam,cba,prob⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
