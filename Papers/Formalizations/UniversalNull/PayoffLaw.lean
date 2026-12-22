import Formalizations.UniversalNull.FiniteDigits

/-! The laws imposed on a named probability of the old algebra are
non-strict. An old positive class can vanish outside its projection.
A separate support test will detect positivity somewhere. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Average Forest
namespace Pricing
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate PayLaw_d / payLaw_m (w A R o L Γ t) in M using K₀ :=
  ⟪(∀ x ∈ A, ∃ r, payoff_sat_l(w,t,x,r)) ∧
    (∀ x ∈ A, ∀ r, payoff_sat_l(w,t,x,r) →
      (Formula.satisfies_extensionalEq_iff_eq(x,o) → ∀ n k, entry_sat_l(n,k,r) →
        Formula.satisfies_isEmpty_iff(k)) ∧
      ((∀ y ∈ A, entry_sat_l(y,x,R)) → ∀ n k, entry_sat_l(n,k,r) →
        Formula.satisfies_extensionalEq_iff_eq(k,n)) ∧
      ∀ Y, entry_sat_l(Y,x,L) → ∀ n k, entry_sat_l(n,k,r) →
        ((∃ p ∈ Γ, p ∈ Y) → Formula.satisfies_extensionalEq_iff_eq(k,n)) ∧
        (¬ (∃ p ∈ Γ, p ∈ Y) → Formula.satisfies_isEmpty_iff(k))) ∧
    ∀ x ∈ A, ∀ y ∈ A, ∀ a r s u, BooleanZF.meet_sat_d(A,R,x,y,o) →
      BooleanZF.join_sat_d(A,R,x,y,a) → payoff_sat_l(w,t,x,r) →
      payoff_sat_l(w,t,y,s) → payoff_sat_l(w,t,a,u) → realSum_sat_l(w,r,s,u)⟫
end

variable {N : Structure.{u}} (Z' : N.Models ZFC) (ι : M.Domain → N.Domain)

def ReadsAt (w A T : M.Domain) (Ω : M.Domain → Prop) (t : N.Domain) : Prop :=
  ∀ x, M.mem x A → ∀ r, Payoff_d
    (kpair_interpretation_l N Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))) (ι w) t (ι x) r →
    ∀ n, M.mem n w → ∀ k, M.mem k w → ∀ Y, Mark_d M T x n k Y →
      ((∃ p, Ω p ∧ M.mem p Y) ↔ Entry_d N (ι n) (ι k) r)

def Realizations (D V w A R o L T : M.Domain) : Prop :=
  ∀ Ω, Generic_d M D V D Ω →
    let N := extension_l M zf D V D Ω
    ∃ (Z' : N.Models ZFC) (ι : M.Domain → N.Domain) (Γ t : N.Domain),
      Function.Injective ι ∧ (∀ x v, N.mem v (ι x) ↔ ∃ y, M.mem y x ∧ ι y = v) ∧
      (∀ v, N.mem v Γ ↔ ∃ p, Ω p ∧ ι p = v) ∧
      PayLaw_d (kpair_interpretation_l N Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z'))))
        (ι w) (ι A) (ι R) (ι o) (ι L) Γ t ∧ ReadsAt Z' ι w A T Ω t

variable (inj : Function.Injective ι) (full : ∀ q v, N.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)

include Z' inj full in
theoremₛ graph_reads {Ω : M.Domain → Prop} {u : N.Domain}
    (read : ∀ a Y, ent a Y T → ((∃ p, Ω p ∧ M.mem p Y) ↔ N.mem (ι a) u)) :
    ReadsAt Z' ι w A T Ω u := by
  intro x _ r pay n hn k hk Y mark
  obtain ⟨a,⟨v,nv,av⟩,ay⟩ := mark
  have key : Label_d N (ι a) (ι x) (ι n) (ι k) :=
    ⟨ι v,image_kpair_l ι full nv,image_kpair_l ι full av⟩
  rw [read a Y ay,pay.2 _ ((image_member_l ι inj full).mpr hn) _ ((image_member_l ι inj full).mpr hk)]
  exact ⟨fun h => ⟨ι a,h,key⟩,fun ⟨q,hq,y⟩ => (label_unique Z' y key) ▸ hq⟩

variable {Ω : M.Domain → Prop}

theoremₛ trace_hit {Γ : N.Domain} (read : ∀ v, N.mem v Γ ↔ ∃ p, Ω p ∧ ι p = v)
    (inj : Function.Injective ι) (full : ∀ q v, N.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (Y : M.Domain) :
    (∃ v, N.mem v Γ ∧ N.mem v (ι Y)) ↔ ∃ p, Ω p ∧ M.mem p Y := by
  constructor
  · rintro ⟨v,hv,vy⟩
    obtain ⟨p,hp,rfl⟩ := (read v).mp hv
    exact ⟨p,hp,(image_member_l ι inj full).mp vy⟩
  exact fun ⟨p,hp,py⟩ => ⟨_,(read _).mpr ⟨p,hp,rfl⟩,(image_member_l ι inj full).mpr py⟩

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
