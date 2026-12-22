import Formalizations.UniversalNull.ReopenedInput
import Formalizations.UniversalNull.LiftMasks
import Formalizations.UniversalNull.ReopenIntegral

/-! Combine both commuting squares and the integral comparison with conditioning over the full recomputed random input. -/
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
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
variable (ord : Cond_order_d M B R B)
    {Ξ : N₁.Domain → Prop} (gg : Generic_d N₁ (ι B) (ι R) (ι B) Ξ)
local_alias "Old" => extension_l M zf B R B (fun p => Ξ (ι p))
local_alias "New" => extension_l N₁ (ZFC.models_zf_l Z') (ι B) (ι R) (ι B) Ξ
local_alias "qv" => Qval_d M B R B (fun p => Ξ (ι p))
local_alias "qv'" => Qval_d N₁ (ι B) (ι R) (ι B) Ξ
open Samples Samples.Pricing Samples.Disintegration Birth Samples.Average Samples.Mesh RandomInput
variable (step : Two_step_d M B R B b A T W C S) (big : Cond_order_d M C S C)
    (reg : Forest.Regular_d M C S D V z) (alg : BooleanZF.Cba_d pairs D V z)
    (top : ∀ p, M.mem p B → ent p b R) (names : FactorNames_d M B R A T t)
    (ck : Check_d M b w k) (bn : BookName_d M B R k t l)
    (ev : PoolEval_d M B b W r) (ng : Gname_d (M := M) B b G) (fu : fn U D Q)
    (codes : ∀ Y u, ent Y u U → RepresentativeName_d M u Y B R b k t A G r)
variable {P' A' T' t' W' C' S' D' V' k' h' O' : N₁.Domain}
    (py' : N₁.IsPowerSetOf P' (ι w))
    (names' : FactorNames_d N₁ (ι B) (ι R) A' T' t')
    (step' : Two_step_d N₁ (ι B) (ι R) (ι B) (ι b) A' T' W' C' S')
    (big' : Cond_order_d N₁ C' S' C') (reg' : Forest.Regular_d N₁ C' S' D' V' (ι z))
    (alg' : BooleanZF.Cba_d target D' V' (ι z))
    (ck' : Check_d N₁ (ι b) (ι w) k')
    (varied : Varying_d N₁ (ι D) (ι U) (ι B) (ι R) k' t' (ι l) C' O')
    (ff : N₁.IsSetFunctionFromTo target h' (ι D) D')
    (map : ∀ a Y, Entry_d N₁ a Y h' ↔ N₁.mem a (ι D) ∧ EventClosure_d N₁ C' S' O' a Y)
local_alias "ordN" => image_cond_order_l kp Z'.1 ι inj full ord
local_alias "gs" => old_generic Z Z' ι inj full gg
local_alias "oz" => preserves_zfc_l ord Z gs
local_alias "nz" => preserves_zfc_l ordN Z' gg
local_alias "ip" => fun {N : Structure.{u}} (zz : N.Models ZFC) =>
  kpair_interpretation_l N zz.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l zz)))
local_alias "hitOld" => Prefix.InFiber M Z B R (fun p => Ξ (ι p))
local_alias "hitNew" => Prefix.InFiber N₁ Z' (ι B) (ι R) Ξ
variable (e : M.Domain → (Old).Domain) (ee : Function.Injective e)
    (ef : ∀ a y, (Old).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ce : ∀ a v, Check_d M b a v → qv v (e a))
    (e' : N₁.Domain → (New).Domain) (ei' : Function.Injective e')
    (ef' : ∀ a y, (New).mem y (e' a) ↔ ∃ x, N₁.mem x a ∧ e' x = y)
    (ce' : ∀ a v, Check_d N₁ (ι b) a v → qv' v (e' a))
    (j : (Old).Domain → (New).Domain) (ji : Function.Injective j)
    (jf : ∀ a y, (New).mem y (j a) ↔ ∃ x, (Old).mem x a ∧ j x = y)
    (jv : ∀ s a, qv s a → qv' (ι s) (j a))
variable {P₀ A₀' T₀' L₀' E₀' Γ X₀' Y₀' H₀' K₀' z₀' g₀' : (Old).Domain}
    {P₁ A₁' T₁' X₁' Y₁' H₁' K₁' z₁' g₁' : (New).Domain}
    (va : qv A A₀') (vt : qv T T₀') (vp : qv t P₀)
    (va' : qv' A' A₁') (vt' : qv' T' T₁') (vp' : qv' t' P₁)
    (gb : Ξ (ι b)) (vl : qv l L₀') (vr : qv r E₀') (vg : qv G Γ)
variable (nr : Name_d M B r)
    (seq : Nat → N₁.Domain) (onto : Function.Surjective seq)
variable (pr : Projection_d pairs C S B R f)
    (coord : ∀ x p, ent x p f ↔ M.mem x C ∧ ∃ s, KPair_d M x p s)
    (base : Forest.Regular_d M B R K H z) (emb : Embedding_d pairs C f K H z D V F E)
    {K' H' F' E' f' X' Y' : N₁.Domain}
    (pr' : Projection_d target C' S' (ι B) (ι R) f')
    (coord' : ∀ x p, Entry_d N₁ x p f' ↔ N₁.mem x C' ∧ ∃ s, KPair_d N₁ x p s)
    (base' : Forest.Regular_d N₁ (ι B) (ι R) K' H' (ι z)) (emb' : Embedding_d target C' f' K' H' (ι z) D' V' F' E')
variable {Λ k₀ l₀ G₀ h₀ : M.Domain} {Λ' k₁ l₁ G₁ h₁ N' R' I' J' a' : N₁.Domain}
    (book : ClosedBook_d M w P Λ)
    (rand : Full_d pairs w P N O) (old : Forest.Regular_d M N O I J z)
    (ck₀ : Check_d M b w k₀) (cl₀ : Check_d M b Λ l₀)
    (tab : CoreTable_d pairs w P N I B R b k₀ t l₀ C G₀)
    (ff₀ : fn h₀ I D)
    (map₀ : ∀ a Y, ent a Y h₀ ↔ M.mem a I ∧ EventClosure_d M C S G₀ a Y)
    (book' : ClosedBook_d N₁ (ι w) P' Λ')
    (rand' : Full_d target (ι w) P' N' R') (old' : Forest.Regular_d N₁ N' R' I' J' (ι z))
    (ck₁ : Check_d N₁ (ι b) (ι w) k₁) (cl₁ : Check_d N₁ (ι b) Λ' l₁)
    (tab' : CoreTable_d target (ι w) P' N' I' (ι B) (ι R) (ι b) k₁ t' l₁ C' G₁)
    (ff' : N₁.IsSetFunctionFromTo target h₁ I' D')
    (map' : ∀ a Y, Entry_d N₁ a Y h₁ ↔ N₁.mem a I' ∧ EventClosure_d N₁ C' S' G₁ a Y)
variable {Q₀ : M.Domain} {Q' ρ' g' : N₁.Domain}
    (ba : BooleanZF.Cba_d pairs K H z) (ba' : BooleanZF.Cba_d target K' H' (ι z))
    (ground' : BooleanZF.Cba_d target I' J' (ι z))
    (table : ActualTable_d zf w B R b W t A T D F z V K Q₀ X)
    (table' : ActualTable_d (ZFC.models_zf_l Z') (ι w) (ι B) (ι R) (ι b) W' t' A' T' D' F' (ι z) V' K' Q' X')
    (inc : N₁.IsSetFunctionFromTo target ρ' (ι I) I')
    (read : ∀ a, M.mem a I → ∀ x', Entry_d N₁ (ι a) x' ρ' → CoreImage Z Z' ι w P N Λ P' N' a x')

include Z Z' hw py inj full ord step big reg alg top names ck bn ev ng fu codes py' names' step' big'
  reg' alg' ck' varied ff map nr onto pr coord base emb pr' coord' base' emb' book rand old ck₀ cl₀ tab ff₀ map₀
    book' rand' old' ck₁ cl₁ tab' ff' map' ba ba' ground' table table' inc read in
theoremₛ reopen_comparison
    (condition : ∀ τ, Charge_d target (ι w) K' H' (ι z) τ → ∃ v t₁,
      ConditionedInput_d target (ι w) K' H' (ι z) τ X' N' R' P' I' J' D' V' F' h₁ g' v t₁) :
    ∀ σ, Charge_d target (ι w) (ι K) (ι H) (ι z) σ →
      ∃ f u, ReopenedInput_d target (ι w) (ι K) (ι H) (ι z) σ (ι X) N' R' P' I' J'
        (ι D) (ι V) (ι F) (ι h₀) ρ' g' f u := by
  have nat := image_omega_kp_l ι inj full zf (ZF.modelsKP (ZFC.models_zf_l Z')) hw
  have src := (boolean_iff Z').mp (transfer_finite_boolean Z Z' ι inj full alg)
  have hom := (lift_two_step Z hw py Z' ι inj full ord step big reg alg top names ck bn ev ng fu codes py'
    names' step' big' reg' alg' ck' varied ff map nr seq onto).1
  have masks : ∀ a y J, Entry_d N₁ a y (ι h₀) → Entry_d N₁ a J ρ' →
      N₁.mem J I' ∧ ∃ v, Entry_d N₁ y v h' ∧ Entry_d N₁ J v h₁ := by
    intro a y J ay aj
    obtain_dep ⟨a,y,xy,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj full ay
    have hj := inc.output_mem_of_pairMember aj
    obtain_dep ⟨v,_,yv⟩ := ff.2.2 _ ((im).mpr (ff₀.output_mem_of_pairMember xy))
    obtain_dep ⟨d,_,jd⟩ := ff'.2.2 _ hj
    have core := read _ (ff₀.input_mem_of_pairMember xy) _ aj
    have eq := lift_masks Z hw py Z' ι inj full ord step big reg alg top names ck bn ev ng fu codes py'
      names' step' big' reg' alg' ck' varied ff map nr seq onto book rand old ck₀ cl₀ tab ff₀ map₀
      book' rand' old' ck₁ cl₁ tab' ff' map' xy yv core jd
    exact ⟨hj,v,yv,eq.symm ▸ jd⟩
  intro σ price
  obtain_dep ⟨τ,ct,ext,compare⟩ := reopen_integral Z hw py Z' ι inj full ord step reg top names ck bn ev ng fu codes py'
    names' step' big' reg' ck' varied ff map nr seq onto base ba base' ba' table table' price
  obtain_dep ⟨v,u,cond⟩ := condition τ ct
  obtain_dep ⟨f,pf,sect,margin⟩ := compare _ cond.2.2.2.2.1
  refine ⟨f,reopen_input Z' nat rand'.2.2.1 rand'.2.1.2.1 rand'.2.2.2.2 old' ground' src
    alg'.toBoolean_d hom seq onto price ct ?_ masks pf sect margin cond⟩
  intro x y r xy xr
  obtain_dep ⟨x,y,xy₀,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj full xy
  have hx := old_member Z Z' ι inj full base base' (emb.1.function.input_mem_of_pairMember xy₀)
  obtain_dep ⟨a,_,ya⟩ := ff.2.2 _ ((im).mpr (emb.1.function.output_mem_of_pairMember xy₀))
  obtain_dep ⟨d,_,xd⟩ := emb'.1.function.2.2 _ hx
  obtain_dep ⟨s,_,xs⟩ := ct.1.choose_spec.2.2.2 _ hx
  have eq := lift_two_step_base Z hw py Z' ι inj full ord step big reg alg top names ck bn ev ng fu codes py'
    names' step' big' reg' alg' ck' varied ff map nr seq onto pr coord base emb pr' coord' base' emb' ba ba' hom xy₀ ya xd
  exact ⟨a,s,ya,eq.symm ▸ xd,xs,ext _ _ _ xr xs⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
