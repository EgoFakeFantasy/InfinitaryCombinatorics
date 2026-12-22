import Formalizations.UniversalNull.ImageSection
import Formalizations.UniversalNull.StageFilter
import Formalizations.UniversalNull.CoreBridge
import Formalizations.UniversalNull.PrincipalSections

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
    (pass : ∀ X Y, ent X Y h → InputFilter Z B₀ R₀ K₀ Ξ₀ Γ₀ X → InputFilter Z B R D Ω Γ₁ Y)
    {D₀' V₀' z₀' : (Mid).Domain}
    (ro : Regular_d Mid A₀' T₀' D₀' V₀' z₀')
    (book : ClosedBook_d Mid (e w) P₀' L₀')
    (link : ∀ a, (Mid).mem a D₀' → ∀ y, Entry_d Ext (j a) y G' ↔
      CoreImage mz ez j (e w) P₀' A₀' L₀' P' A' a y)
    (fnG : (Ext).IsSetFunctionFromTo tar G' (j D₀') K')

include Z hw py ord gen va vt gb stage vp chk inj all onto nat random hom cell seen old ord₀ gen₀
  va₀ vt₀ gb₀ vp₀ ce ei ef nat₀ rand₀ ji jf comm gg₀ pass ro book link fnG in
theoremₛ core_hit_transfer :
    ∀ a, (Mid).mem a D₀' → ∀ y, Entry_d Ext (j a) y G' →
      (∃ p, Γ₀ p ∧ (Mid).mem p a) → ∃ q, Γ₁ q ∧ (Ext).mem q y := by
  rintro a ha y ay ⟨p,gp,pa⟩
  have hp := (gg₀.proper _ gp).1
  have st := old
  obtain_dep ⟨_,_,_,_,_,_,_,step₀,big₀,_,_,_,_,_,_,reg₀,_⟩ := st
  obtain_dep ⟨d,u,v,dc,gu,du,val⟩ := (two_step_fiber_l ord₀ zf gen₀ step₀ gb₀ va₀ _).mp hp
  obtain_dep ⟨U,op,dx,least⟩ := ropen_condition_l zf big₀ dc (proper Z dc)
  have oa₀ := rand₀.2.2.1
  obtain_dep ⟨L,ol,sl,last⟩ := ropen_condition_l (ZFC.models_zf_l mz) oa₀ hp (proper mz hp)
  have loc : Rpr_d A₀' T₀' A₀' p L := ⟨ol,sl,last⟩
  have pr : Rpr_d C₀ S₀ C₀ d U := ⟨op,dx,least⟩
  have sectionU := principal_hits Z ord₀ step₀ big₀ reg₀ gen₀ va₀ vt₀ gb₀ oa₀ pr du gu val loc
  have hu := (reg₀.1 _).mpr op
  obtain_dep ⟨x,_,ux⟩ := hom.function.2.2 _ hu
  obtain_dep ⟨_,q,gq,hx⟩ := pass _ _ ux ⟨hu,p,gp,(sectionU _).mpr sl⟩
  have hl := (ro.1 _).mpr ol
  obtain_dep ⟨r,_,lr⟩ := fnG.2.2 _ ((image_member_l j ji jf).mpr hl)
  have cl := (link _ hl _).mp lr
  have ca := (link _ ha _).mp ay
  have ew := comm w
  have sub := lifted_order mz ez j ji jf nat₀ rand₀.2.1.1 (ew.symm ▸ nat) (ew.symm ▸ random.2.1.1)
    rand₀ (ew.symm ▸ random) book cl ca (last _ ((ro.1 _).mp ha) pa)
  obtain_dep ⟨X,Y,mx,rep,core,rep'⟩ := cl
  have read := image_section_by_cores Z hw py ord gen va vt gb stage vp ι chk inj all enum onto
    nat random hom cell seen old ord₀ gen₀ va₀ vt₀ gb₀ vp₀ e ce ei ef nat₀ rand₀ j ji jf comm ux
    book mx (fun s => (sectionU s).trans (rep s)) (ew ▸ core) q
  rw [ew] at rep'
  exact ⟨q,gq,sub _ ((rep' q).mpr (read.mp hx))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
