import Formalizations.UniversalNull.StarFilterLeg
import Formalizations.UniversalNull.FlatDigit
import Formalizations.UniversalNull.LinkedMarginal
import Formalizations.UniversalNull.NaturalIntegrals
import Formalizations.UniversalNull.StateLift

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
open RandomInput
variable {Φ Ψ Λ Ξ Δ Θ Φ₁ Ψ₁ Λ₁ Δ₁ y₁ B₁ G₁ H₁ N₁ O₁ : M.Domain}
open Forest Insertion Samples.Pricing
variable (ord : Cond_order_d M B R B) (step : Two_step_d M B R B b A T W C S)
    (big : Cond_order_d M C S C) (reg : Forest.Regular_d M C S D V z)
    (alg : BooleanZF.Cba_d pairs D V z)
    (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
    (cols : StageColumns_d M B R f D Φ)
variable {Ω : M.Domain → Prop} (gen : Generic_d M B R B Ω)
local_alias "Ext" => extension_l M zf B R B Ω
local_alias "ez" => preserves_zfc_l ord Z gen
local_alias "tar" => kpair_interpretation_l Ext (And.left ez) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l ez)))
local_alias "hit" => Prefix.InFiber M Z B R Ω
variable {A' T' P' s' t' u' v' K' H' z' g' X' Y' G' r' Γ : (Ext).Domain}
    (va : Qval_d M B R B Ω A A') (vt : Qval_d M B R B Ω T T') (gb : Ω b)
    (oa : Cond_order_d Ext A' T' A')
variable (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
variable (vp : Qval_d M B R B Ω t P')
    (ι : M.Domain → (Ext).Domain)
    (chk : ∀ x t, Check_d M b x t → Qval_d M B R B Ω t (ι x))
    (inj : Function.Injective ι)
    (all : ∀ q v, (Ext).mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    {O' C' L' U' V' : (Ext).Domain}
local_alias "mem'" => image_member_l ι inj all
local_alias "rand" => Full_d tar (ι w) P' A' T'
local_alias "ex" => fun u v => Expand_d (Ext) (ι w) P' (ι u) v
variable (nat : (Ext).IsOmega (ι w)) (random : rand)
    (hom : BooleanZF.Cbh_d pairs K₀ E₀ o D V z h)
    (sub : M.MemberSubset I K₀) (sup : BooleanZF.Bsup_d pairs K₀ E₀ I Y)
    (yy : ent Y y h)
variable {B₀ : M.Domain} (rows : OpenTiles_d pairs w P B₀ K₀ E₀ Φ₁ Ψ₁ L I)
    (cell : ∀ U j j', ent U j Ψ₁ → ent j j' h → ent U j' Ψ)
    {Ξ₀ : M.Domain → Prop} (seen : ∀ p i i', ent p i Φ₁ → ent i i' h →
      ∀ s, hit i' s ↔ (Ext).mem s A' ∧ Ξ₀ p)
variable {R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ o A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁)
    (ord₀ : Cond_order_d M B₀ R₀ B₀) (gen₀ : Generic_d M B₀ R₀ B₀ Ξ₀)
local_alias "Mid" => extension_l M zf B₀ R₀ B₀ Ξ₀
local_alias "mz" => preserves_zfc_l ord₀ Z gen₀
local_alias "med" => kpair_interpretation_l Mid (And.left mz) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l mz)))
local_alias "prev" => Prefix.InFiber M Z B₀ R₀ Ξ₀
variable {A₀' T₀' P₀' X₀' Y₀' L₀' O₀' : (Mid).Domain}
    (va₀ : Qval_d M B₀ R₀ B₀ Ξ₀ A₀ A₀') (vt₀ : Qval_d M B₀ R₀ B₀ Ξ₀ T₀ T₀')
    (gb₀ : Ξ₀ b₀) (vp₀ : Qval_d M B₀ R₀ B₀ Ξ₀ t₀ P₀')
    (e : M.Domain → (Mid).Domain)
    (ce : ∀ x t, Check_d M b₀ x t → Qval_d M B₀ R₀ B₀ Ξ₀ t (e x))
    (ei : Function.Injective e)
    (ef : ∀ q v, (Mid).mem v (e q) ↔ ∃ x, M.mem x q ∧ e x = v)
    (nat₀ : (Mid).IsOmega (e w)) (rand₀ : Full_d med (e w) P₀' A₀' T₀')
    (j : (Mid).Domain → (Ext).Domain) (ji : Function.Injective j)
    (jf : ∀ a y, (Ext).mem y (j a) ↔ ∃ x, (Mid).mem x a ∧ j x = y)
    (comm : ∀ a, j (e a) = ι a)


variable {Γ₀ : (Mid).Domain → Prop} {Γ₁ : (Ext).Domain → Prop}
    (gg₀ : Generic_d Mid A₀' T₀' A₀' Γ₀)
    (gg₁ : Generic_d Ext A' T' A' Γ₁)
    (path : InputPath_d pairs K₀ E₀ o Φ₁ Ψ₁ D V z Φ Ψ Δ h)
    (sq : ∀ X Y, ent X Y h →
      (InputFilter Z B R D Ω Γ₁ Y ↔ InputFilter Z B₀ R₀ K₀ Ξ₀ Γ₀ X))
    (co : ∀ p v, ent p v Δ → (Ω v ↔ Ξ₀ p))
    {I₀ J₀ I₁ J₁ : M.Domain}
    (lo : PositivePart_d M K₀ E₀ o I₀ J₀) (hi : PositivePart_d M D V z I₁ J₁)
    (raw : ∀ X Y, ent X Y l ↔ M.mem X I₀ ∧ ent X Y h)
    (leg : ∀ X Y, ent X Y l →
      (InputFilter Z B R D Ω Γ₁ Y ↔ InputFilter Z B₀ R₀ K₀ Ξ₀ Γ₀ X))
open Samples Samples.Pricing Samples.Average Samples.Disintegration Birth YesMetaZFC.SetTheory.InnerModel
variable {K₄ H₄ z₄ D₄ V₄ F₄ h₄ χ₄ Y₄ L₄ o₄ δ₄ j₄ X₄ σ₄ s₄ u₄
          K₅ H₅ z₅ D₅ V₅ F₅ h₅ χ₅ Y₅ L₅ o₅ δ₅ j₅ X₅ σ₅ s₅ u₅
          Λ₄ Δ₄ g₄ N₄ O₄ I₄ J₄ m₄ n₄ hᵣ : M.Domain}

variable (Λ₀ : kpair_convention_l.Interpretation M) in
set_predicate RatedSquare_d / ratedSquare_m (w P N₄ O₄ I₄ J₄ z₅ Λ₄ Δ₄ K₄ H₄ z₄ D₄ V₄ X₄ h₄ χ₄ δ₄ Y₄ K₅ H₅ D₅ V₅ X₅ h₅ χ₅ δ₅ Y₅ m₄ n₄ hᵣ)
    in M using Λ₀ :=
  ⟪RandomInput.full_sat_l(w,P,N₄,O₄) ∧ regular_sat_l(N₄,O₄,I₄,J₄,z₅) ∧
    closedBook_sat_l(w,P,Λ₄) ∧ maskBook_sat_l(w,P,N₄,I₄,Δ₄) ∧
    futureIntegrals_sat_l(w,K₄,H₄,z₄,K₅,H₅,z₅,X₄,X₅,n₄,hᵣ) ∧
    BooleanZF.cbh_sat_l(D₄,V₄,z₄,D₅,V₅,z₅,hᵣ) ∧ BooleanZF.cba_sat_l(D₄,V₄,z₄) ∧
    (∀ x ∈ D₄, ∀ n ∈ w, ∃ U, digitCuts_sat_l(w,K₄,H₄,z₄,X₄,x,n,U)) ∧
    (∀ a ∈ I₄, ∃ X Y, entry_sat_l(a,X,h₄) ∧ entry_sat_l(a,Y,h₅) ∧ entry_sat_l(X,Y,hᵣ)) ∧
    (∀ x y, entry_sat_l(x,y,hᵣ) → ∃ X Y, entry_sat_l(x,X,χ₄) ∧ entry_sat_l(y,Y,χ₅) ∧ entry_sat_l(X,Y,hᵣ)) ∧
    Formula.satisfies_isFunctionFromTo_iff(δ₄,K₄,Y₄) ∧ Formula.satisfies_isFunctionFromTo_iff(δ₅,K₅,Y₅) ∧
    ∀ x y, entry_sat_l(x,y,n₄) → ∃ p q, entry_sat_l(x,p,δ₄) ∧ entry_sat_l(y,q,δ₅) ∧ entry_sat_l(p,q,m₄)⟫

include ord gen gb chk in
theoremₛ read_alignment (hb : M.mem b B)
    (later : FutureIntegrals_d M w K₄ H₄ z₄ K₅ H₅ z₅ X₄ X₅ n₄ hᵣ) :
    AlignedIntegrals_d tar (ι w) (ι K₄) (ι H₄) (ι z₄) (ι K₅) (ι H₅) (ι z₅)
      (ι X₄) (ι X₅) (ι n₄) (ι hᵣ) := by
  obtain_dep ⟨row,cks,force⟩ := later _ _ _ ord hb
  let η : Env Ext 11 := ⟨Surface.sp_cons (ι w) (Surface.sp_cons (ι K₄) (Surface.sp_cons (ι H₄) (Surface.sp_cons (ι z₄) (Surface.sp_cons (ι K₅) (Surface.sp_cons (ι H₅) (Surface.sp_cons (ι z₅) (Surface.sp_cons (ι X₄) (Surface.sp_cons (ι X₅) (Surface.sp_cons (ι n₄) (Surface.sp_cons (ι hᵣ) (Fin.elim0))))))))))),fun _ => ι w⟩
  have ok := (forcing_closed_truth_l zf ord gen alignedIntegrals_m alignedIntegrals_m_freeClosed
    ⟨row,fun _ => B⟩ η (by
      refine Fin.cases (chk _ _ (cks 0)) ?_
      refine Fin.cases (chk _ _ (cks 1)) ?_
      refine Fin.cases (chk _ _ (cks 2)) ?_
      refine Fin.cases (chk _ _ (cks 3)) ?_
      refine Fin.cases (chk _ _ (cks 4)) ?_
      refine Fin.cases (chk _ _ (cks 5)) ?_
      refine Fin.cases (chk _ _ (cks 6)) ?_
      refine Fin.cases (chk _ _ (cks 7)) ?_
      refine Fin.cases (chk _ _ (cks 8)) ?_
      refine Fin.cases (chk _ _ (cks 9)) ?_
      refine Fin.cases (chk _ _ (cks 10)) ?_
      exact fun i => i.elim0)).mp ⟨b,gb,force⟩
  exact (alignedIntegrals_sat_l tar (ez).1 η).mp ok

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
