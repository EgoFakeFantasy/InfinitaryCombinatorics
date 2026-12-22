import Formalizations.UniversalNull.TestedDigits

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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
open Samples Samples.Pricing Samples.Average Samples.Disintegration Birth BooleanZF
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "tar" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
variable (ord : Cond_order_d M D R D)
    (hb : M.mem b D) (top : ∀ p, M.mem p D → ent p b R)
    (reg : Forest.Regular_d M D R B S z) (alg : Cba_d pairs B S z)
    (nt : NamedCharge_d M w D R b A E o t)
    (truth : TruthDigits_d M w D R b t A B T)
    (seq : Nat → N₁.Domain) (onto : Function.Surjective seq)
local_alias "ordN" => image_cond_order_l kp Z'.1 ι inj full ord
local_alias "bt" => (im).mpr hb
local_alias "high" => checked_roof Z Z' ι inj full top
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))

open Samples.Mesh RandomInput
variable {K' H' J' I' F' G' N' f' s' : N₁.Domain}
    (nat : N₁.IsOmega (ι w))

    (pr : Probability_d pairs w B S z σ) (hx : M.mem x A)
    {B' S' z' τ' h' : N₁.Domain}
    (pr' : Probability_d tar (ι w) B' S' z' τ')
    (inc : Bh_d tar (ι B) (ι S) (ι z) B' S' z' h') (marg : Marginal_d N₁ h' (ι σ) τ')
    (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    {D' R' b' C' L' c' v' y' Q' : N₁.Domain}
    (ord' : Cond_order_d N₁ D' R' D')
    (hb' : N₁.mem b' D') (top' : ∀ p, N₁.mem p D' → Entry_d N₁ p b' R')
    (reg' : Forest.Regular_d N₁ D' R' B' S' z') (alg' : Cba_d tar B' S' z')
    (nc : NamedCharge_d N₁ (ι w) D' R' b' C' L' c' v') (hy : N₁.mem y' C')
    (exh : Exhaustive_d tar (ι w) B' S' z' τ') (tests : TestAlgebra_d tar B' S' z' Q')
    (same : ∀ d, N₁.mem d Q' → ∃ W r s, M.mem W B ∧ Entry_d N₁ (ι W) d h' ∧
      MaskedMoment_d pairs w D R b B S z σ t x W r ∧
      MaskedMoment_d tar (ι w) D' R' b' B' S' z' τ' v' y' d s ∧ ValueEq_d N₁ (ι r) s)

def ShownDigit (M : Structure.{u}) (Γ : M.Domain → Prop) (T x n i : M.Domain) : Prop :=
  ∃ X, Mark_d M T x n i X ∧ ∃ p, Γ p ∧ M.mem p X

include Z Z' inj full hw ord hb top reg alg nt truth onto nat pr hx pr' inc marg surj
    ord' hb' top' reg' alg' nc hy exh tests same in
theoremₛ tested_votes {Γ : M.Domain → Prop} {Ξ' : N₁.Domain → Prop}
    (gg' : Generic_d N₁ D' R' D' Ξ')
    (pass : ∀ X, M.mem X B → ∀ Y, Entry_d N₁ (ι X) Y h' →
      (∃ p, Γ p ∧ M.mem p X) → ∃ q, Ξ' q ∧ N₁.mem q Y) :
    ∃ U, TruthDigits_d N₁ (ι w) D' R' b' v' C' B' U ∧
    ∀ n, M.mem n w → ∀ i, M.mem i w → ∀ j, M.mem j w →
      ShownDigit M Γ T x n i → ShownDigit N₁ Ξ' U y' (ι n) (ι j) →
      (∀ a, M.mem a i → M.mem a j ∨ a = j) ∧ (∀ a, M.mem a j → M.mem a i ∨ a = i) := by
  obtain_dep ⟨U,tb,ag⟩ := tested_digits Z hw Z' ι inj full ord hb top reg alg nt truth seq onto
    nat pr hx pr' inc marg enum surj ord' hb' top' reg' alg' nc hy exh tests same
  refine ⟨U,tb,?_⟩
  rintro n hn i hi j hj ⟨X,m,h⟩ ⟨V,m',q,gq,qv⟩
  have xb := mark_mem truth.1 hx hn hi m
  obtain_dep ⟨Y,yb,xy⟩ := inc.function.2.2 _ ((im).mpr xb)
  obtain_dep ⟨p,gp,py⟩ := pass _ xb _ xy h
  have vb := mark_mem tb.1 hy ((im).mpr hn) ((im).mpr hj) m'
  obtain_dep ⟨d,gd,dp,dq⟩ := gg'.directed _ _ gp gq
  have hd := gg'.proper _ gd
  exact ag _ hn _ hi _ hj _ _ _ m xy m' ⟨d,
    ((reg'.1 _).mp yb).2.1 _ _ (gg'.proper _ gp).1 ⟨hd.1,hd.2,dp⟩ py,
    ((reg'.1 _).mp vb).2.1 _ _ (gg'.proper _ gq).1 ⟨hd.1,hd.2,dq⟩ qv⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
