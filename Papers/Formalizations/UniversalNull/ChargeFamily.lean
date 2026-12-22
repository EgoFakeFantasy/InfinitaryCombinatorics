import Formalizations.UniversalNull.ChargeMotion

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
open Support Birth
variable {W₀' W₁' Λ Φ Ψ Δ Θ z₀ z₁ : M.Domain}
variable (e : M.Domain → (atD Ω).Domain) (ce : chkD Ω e)
    (inj : Function.Injective e)
    (full : ∀ x y, (atD Ω).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)

include od gen hb ce inj full in
theoremₛ evaluated_family (names : ∀ t, M.mem t H → Name_d M D t) (small : card H w) :
    ∃ K, (atD Ω).CardinalLessOrEqual (interp (ezD gen)) K (e w) ∧
      ∀ v, (atD Ω).mem v K ↔ ∃ t, M.mem t H ∧ valD Ω t v := by
  obtain_dep ⟨u,un⟩ := ng_name_exists_l M zf D H
  obtain_dep ⟨K,vk⟩ := name_value_l (R := V) (z := D) (U := Ω) un.1
  have read := ng_value_l od zf gen un vk
  obtain_dep ⟨F,rel,graph⟩ := ng_graph_l od zf gen hb names e ce
  have fx : (atD Ω).IsSetFunctionFromTo (interp (ezD gen)) F (e H) K := by
    refine ⟨⟨rel,?_⟩,?_,?_⟩
    · intro x y v xy xv
      obtain_dep ⟨s,_,sx,sy⟩ := (graph _ _).mp xy
      obtain_dep ⟨t,_,tx,tv⟩ := (graph _ _).mp xv
      obtain rfl := inj (sx.trans tx.symm)
      exact qval_unique_l sy tv
    · intro x
      constructor
      · intro hx
        obtain_dep ⟨t,ht,rfl⟩ := (full _ _).mp hx
        obtain_dep ⟨v,tv⟩ := name_value_l (R := V) (z := D) (U := Ω) (names _ ht)
        exact ⟨v,(graph _ _).mpr ⟨t,ht,rfl,tv⟩⟩
      rintro ⟨y,xy⟩
      obtain_dep ⟨s,hs,rfl,_⟩ := (graph _ _).mp xy
      exact (image_member_l e inj full).mpr hs
    intro x hx
    obtain_dep ⟨t,ht,rfl⟩ := (full _ _).mp hx
    obtain_dep ⟨v,tv⟩ := name_value_l (R := V) (z := D) (U := Ω) (names _ ht)
    exact ⟨v,(read _).mpr ⟨t,ht,tv⟩,(graph _ _).mpr ⟨t,ht,rfl,tv⟩⟩
  obtain_dep ⟨i,ii⟩ := small
  refine ⟨K,CantorMass.trans (ezD gen) (family_size (ezD gen) fx ?_) ⟨e i,image_injection_l e inj full ii⟩,read⟩
  intro y
  refine (read _).trans ⟨fun ⟨s,hs,sy⟩ => ⟨_,(graph _ _).mpr ⟨s,hs,rfl,sy⟩⟩,?_⟩
  rintro ⟨x,xy⟩
  obtain_dep ⟨s,hs,_,sy⟩ := (graph _ _).mp xy
  exact ⟨s,hs,sy⟩

section
variable (I₀ : kpair_convention_l.Interpretation M)
set_predicate MovingOver_d / movingOver_m (w D V b g W G) in M using I₀ :=
  ⟪(∃ l, l ∈ G) ∧ Formula.satisfies_cardinalLessOrEqual_iff(G,w) ∧
    (∀ l ∈ G, aut_sat_l(D,V,D,l) ∧ entry_sat_l(b,b,l) ∧
      ∀ p q i, entry_sat_l(p,q,l) → entry_sat_l(p,i,g) → entry_sat_l(q,i,g)) ∧
    ∀ p q i j, entry_sat_l(p,i,g) → entry_sat_l(q,j,g) → entry_sat_l(i,j,W) →
      ∃ l ∈ G, ∃ v, entry_sat_l(p,v,l) ∧ cmp_sat_l(D,V,D,q,v)⟫

set_predicate ChargeCover_d / chargeCover_m (w D V b A R z C W f g N) in M using I₀ :=
  ⟪(∃ t, t ∈ N) ∧ Formula.satisfies_cardinalLessOrEqual_iff(N,w) ∧
    (∀ t ∈ N, namedCharge_sat_l(w,D,V,b,A,R,z,t)) ∧
    (∀ t ∈ N, ∀ x ∈ C, ∀ p ∈ D, chargeAt_sat_l(D,V,b,t,x,p) →
      ∃ i j, entry_sat_l(x,i,f) ∧ entry_sat_l(p,j,g) ∧ entry_sat_l(j,i,W)) ∧
    ∀ x ∈ C, ∃ t ∈ N, ∃ p ∈ D, chargeAt_sat_l(D,V,b,t,x,p)⟫
end

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
