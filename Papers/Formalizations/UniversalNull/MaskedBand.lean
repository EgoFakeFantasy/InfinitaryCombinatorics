import Formalizations.UniversalNull.MaskDigits

/-! On a region where a section digit is controlled, a rectangle has that digit up to one unit on the base event, and zero on its Boolean complement. -/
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
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}
variable (alg : Cba_d pairs B S z) (tab : Pricing.Table_d M w A B T)
    (hx : M.mem x A) (n : Mesh Z hw)

open Forest Insertion Samples.Disintegration

open RandomInput YesMetaZFC.SetTheory.InnerModel
variable {Ψ Φ : M.Domain}
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (table : ActualTable_d zf w B R b W t A T D F z V K Q X)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

section
variable (M : Structure.{u})
set_predicate DigitGap_d / digitGap_m (a l) in M :=
  ⟪(∀ i ∈ a, i ∈ l ∨ Formula.satisfies_extensionalEq_iff_eq(i,l)) ∧
    (∀ i ∈ l, i ∈ a ∨ Formula.satisfies_extensionalEq_iff_eq(i,a))⟫
set_predicate LocalDigit_d / localDigit_m (w T x m a U) in M :=
  ⟪∀ l ∈ w, ∀ W, Pricing.mark_sat_l(T,x,m,l,W) →
    (∃ p ∈ W, p ∈ U) → DigitGap_d(a,l)⟫
set_predicate MaskedBand_d / maskedBand_m (w T d m a U Y N) in M :=
  ⟪∀ l ∈ w, ∀ W, Pricing.mark_sat_l(T,d,m,l,W) →
    ((∃ p ∈ W, p ∈ U ∧ p ∈ Y) → DigitGap_d(a,l)) ∧
    ((∃ p ∈ W, p ∈ N) → Formula.satisfies_isEmpty_iff(l))⟫
end

include stage table onto in
theoremₛ masked_band (hx : M.mem x D) (yy : ent Y y F) (meet : Meet_d pairs D V x y d)
    (neg : Imp_d pairs K H Y z N) (hm : M.mem m w) (hu : M.mem U K)
    (ok : LocalDigit_d M w X x m a U) : MaskedBand_d M w X d m a U Y N := by
  have st := stage
  obtain_dep ⟨ord,_,_,base,ba,_,_,_,_,_,_,_,_,_,_,_,_,emb,_⟩ := st
  have hy := emb.1.function.input_mem_of_pairMember yy
  have op := (base.1 _).mp hy
  intro l hl W mw
  constructor
  · rintro ⟨p,pw,pu,py⟩
    have hp := op.1 _ py
    obtain_dep ⟨Γ,gen,gp⟩ := internal_generic_l ord enum onto hp.1 hp.2
    obtain_dep ⟨V,hv,mv,q,gq,qv⟩ :=
      (mask_digits Z stage table hx yy meet hm hl mw gen ⟨p,gp,pw⟩).1 ⟨p,gp,py⟩
    obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
    have hr := gen.proper _ gr
    exact ok l hl V mv ⟨r,((base.1 _).mp hv).2.1 _ _ (gen.proper _ gq).1
      ⟨hr.1,hr.2,rq⟩ qv,((base.1 _).mp hu).2.1 _ _ hp.1 ⟨hr.1,hr.2,rp⟩ pu⟩
  rintro ⟨p,pw,pn⟩
  have on' := (base.1 _).mp neg.1
  have hp := on'.1 _ pn
  obtain_dep ⟨Γ,gen,gp⟩ := internal_generic_l ord enum onto hp.1 hp.2
  apply (mask_digits Z stage table hx yy meet hm hl mw gen ⟨p,gp,pw⟩).2
  rintro ⟨q,gq,qy⟩
  obtain_dep ⟨r,gr,rp,rq⟩ := gen.directed p q gp gq
  have hr := gen.proper _ gr
  obtain_dep ⟨L,mt⟩ := ba.meet _ _ hy neg.1
  have eq := (ba.toBoolean_d.neg_test_l pairs hy hy neg mt).mp (ba.order.refl _ hy)
  have rl := (ropen_meet_values_l zf base.1 base.2.2 ba.toBoolean_d hy neg.1 mt r).mpr
    ⟨op.2.1 _ _ (gen.proper _ gq).1 ⟨hr.1,hr.2,rq⟩ qy,
     on'.2.1 _ _ hp.1 ⟨hr.1,hr.2,rp⟩ pn⟩
  exact base.2.1 _ (eq ▸ rl)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
