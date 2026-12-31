import Formalizations.UniversalNull.ClassOperations
import Formalizations.UniversalNull.PayoffTable

/-! Code all values of a probability on the classes as one relation.
The code records even the exact choices of digits made by the original
probability, with no further rounding. -/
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

theoremₛ unique_payoff (p : Payoff_d pairs w t x r) (q : Payoff_d pairs w t x s) : r = s := by
  apply p.1.1.1.1.eq_of_pairMember_iff Z.1 q.1.1.1.1
  intro n k
  constructor
  · intro h
    have hn := p.1.1.input_mem_of_pairMember h
    have hk := p.1.1.output_mem_of_pairMember h
    exact (q.2 _ hn _ hk).mpr ((p.2 _ hn _ hk).mp h)
  intro h
  have hn := q.1.1.input_mem_of_pairMember h
  have hk := q.1.1.output_mem_of_pairMember h
  exact (p.2 _ hn _ hk).mpr ((q.2 _ hn _ hk).mp h)

theoremₛ code_charges (ff : fn f A C) (pr : Charge_d pairs w C S z g) :
    ∃ t, (∀ x X r, ent x X f → ent X r g → Payoff_d pairs w t x r) ∧
      ∀ x X r, ent x X f → Payoff_d pairs w t x r → ent X r g := by
  obtain ⟨P,_,gg⟩ := pr.1
  obtainₛ E,pw := ⟪w × w⟫ using pairs
  obtainₛ I,pe := ⟪A × E⟫ using pairs
  obtainₛ t,cut := ⟪a ∈ I | ∃ x X r n k, label_sat_l(a,x,n,k) ∧
      entry_sat_l(x,X,f) ∧ entry_sat_l(X,r,g) ∧ entry_sat_l(n,k,r)⟫
  have read x X r (xx : ent x X f) (xr : ent X r g) : Payoff_d pairs w t x r := by
    refine ⟨(pr.2.1 _ _ xr).1,?_⟩
    intro n hn k hk
    constructor
    · intro nk
      obtain ⟨a,v,vh,av⟩ := label_exists Z x n k
      have h : Label_d M a x n k := ⟨v,vh,av⟩
      have ai := (pe a).mpr ⟨x,ff.input_mem_of_pairMember xx,v,(pw v).mpr ⟨n,hn,k,hk,vh⟩,av⟩
      exact ⟨a,(cut a).mpr ⟨ai,x,X,r,n,k,h,xx,xr,nk⟩,h⟩
    rintro ⟨a,ha,b,hb,ab⟩
    obtain ⟨_,y,Y,s,m,l,⟨c,hc,ac⟩,yy,ys,ml⟩ := (cut a).mp ha
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ab ac
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hb hc
    have e := ff.1.2 _ _ _ xx yy
    subst Y
    exact gg.1.2 _ _ _ ys xr ▸ ml
  refine ⟨t,read,?_⟩
  intro x X r xx pay
  obtain ⟨s,_,xs⟩ := gg.2.2 _ (ff.output_mem_of_pairMember xx)
  exact unique_payoff Z (read _ _ _ xx xs) pay ▸ xs

theoremₛ code_classes (ff : fn f A C) (pr : Probability_d pairs w C S z g) :
    ∃ t, (∀ x X r, ent x X f → ent X r g → Payoff_d pairs w t x r) ∧
      ∀ x X r, ent x X f → Payoff_d pairs w t x r → ent X r g := by
  exact code_charges Z ff (charge_of_price Z pr)

end Pricing
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
