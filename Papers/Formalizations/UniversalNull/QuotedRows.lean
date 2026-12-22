import Formalizations.UniversalNull.CoreSection

/-! A prescribed row (Y,d,r) asks that the conditional price of d be
r on the base event Y and zero off it. Values are compared as reals. -/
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
variable (M : Structure.{u})
set_predicate Quote_d / quote_m (Q Y d r) in M :=
  ⟪∃ a ∈ Q, Pricing.label_sat_l(a,Y,d,r)⟫
end

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate BranchPrices_d / branchPrices_m (w Γ Q t) in M using K₀ :=
  ⟪∀ Y d r s, quote_sat_l(Q,Y,d,r) → payoff_sat_l(w,t,d,s) →
    ((∃ p ∈ Γ, p ∈ Y) → valueEq_sat_l(r,s)) ∧
    (¬ (∃ p ∈ Γ, p ∈ Y) → ∀ n k, entry_sat_l(n,k,s) → Formula.satisfies_isEmpty_iff(k))⟫

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate QuotedLaw_d / quotedLaw_m (t Γ L o R A B w Q) bound in M using K₀ :=
  ⟪payLaw_sat_l(w,A,R,o,L,Γ,t) ∧ (∀ x ∈ A, ∀ r, payoff_sat_l(w,t,x,r) →
      (∃ p ∈ Γ, supports_sat_l(A,R,B,L,x,p)) → nonzeroValue_sat_l(r)) ∧
    branchPrices_sat_l(w,Γ,Q,t)⟫

open YesMetaZFC.SetTheory.Internal
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (e : M.Domain → N₁.Domain)
    (inj : Function.Injective e) (all : ∀ q y, N₁.mem y (e q) ↔ ∃ a, M.mem a q ∧ e a = y)

include Z Z' inj all in
theoremₛ pull_quote {Y' d' r' : N₁.Domain} (q : Quote_d N₁ (e Q) Y' d' r') :
    ∃ Y d r, Quote_d M Q Y d r ∧ e Y = Y' ∧ e d = d' ∧ e r = r' := by
  obtain ⟨a,aq,h,dr,ya⟩ := q
  obtain ⟨b,bq,rfl⟩ := (all Q _).mp aq
  obtain ⟨Y,v,bv,rfl,rfl⟩ := image_kpair_pull_l kp Z'.1 e inj all ya
  obtain ⟨d,r,vr,rfl,rfl⟩ := image_kpair_pull_l kp Z'.1 e inj all dr
  exact ⟨Y,d,r,⟨b,bq,v,vr,bv⟩,rfl,rfl,rfl⟩

include inj all in
theoremₛ check_quote (q : Quote_d M Q Y d r) : Quote_d N₁ (e Q) (e Y) (e d) (e r) := by
  obtain ⟨a,aq,h,dr,ya⟩ := q
  exact ⟨e a,(image_member_l e inj all).mpr aq,e h,image_kpair_l e all dr,image_kpair_l e all ya⟩

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate RectRows_d / rectRows_m (K D V F h g Q) in M using K₀ :=
  ⟪∀ Y d r, quote_sat_l(Q,Y,d,r) ↔ Y ∈ K ∧ ∃ a x y, entry_sat_l(a,x,h) ∧
    entry_sat_l(a,r,g) ∧ entry_sat_l(Y,y,F) ∧ BooleanZF.meet_sat_d(D,V,x,y,d)⟫

theoremₛ rect_rows (pg : Probability_d pairs w I J z g) (K D V F h : M.Domain) :
    ∃ Q, RectRows_d pairs K D V F h g Q := by
  obtain ⟨P,_,fg⟩ := pg.1
  obtainₛ U,du := ⟪D × P⟫ using pairs
  obtainₛ W,kw := ⟪K × U⟫ using pairs
  obtainₛ Q,cut := ⟪u ∈ W | ∃ Y ∈ K, ∃ d r a x y, Pricing.label_sat_l(u,Y,d,r) ∧
    entry_sat_l(a,x,h) ∧ entry_sat_l(a,r,g) ∧ entry_sat_l(Y,y,F) ∧
    BooleanZF.meet_sat_d(D,V,x,y,d)⟫ using pairs
  refine ⟨Q,?_⟩
  intro Y d r
  constructor
  · rintro ⟨u,uq,b,dr,bu⟩
    obtain ⟨_,X,hx,i,j,a,x,y,⟨v,ij,vu⟩,rest⟩ := (cut _).mp uq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M bu vu
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M dr ij
    exact ⟨hx,a,x,y,rest⟩
  rintro ⟨hy,a,x,y,ax,ar,yy,m⟩
  obtain ⟨u,b,dr,bu⟩ := label_exists Z Y d r
  exact ⟨u,(cut u).mpr ⟨(kw _).mpr ⟨Y,hy,b,(du _).mpr ⟨d,m.1,r,fg.output_mem_of_pairMember ar,dr⟩,bu⟩,
    Y,hy,d,r,a,x,y,⟨b,dr,bu⟩,ax,ar,yy,m⟩,b,dr,bu⟩

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
