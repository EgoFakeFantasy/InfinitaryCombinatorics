import Formalizations.UniversalNull.CoreHitTransfer
import Formalizations.UniversalNull.InputPath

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

include old stage gen gen₀ gb gb₀ va va₀ vt vt₀ gg₀ gg₁ path raw leg lo hi in
theoremₛ star_filter_leg : ∀ X Y, ent X Y h →
    (InputFilter Z B R D Ω Γ₁ Y ↔ InputFilter Z B₀ R₀ K₀ Ξ₀ Γ₀ X) := by
  intro X Y xy
  have hx := path.1.function.input_mem_of_pairMember xy
  by_cases hz : X = o
  · subst X
    obtain rfl := path.1.function.1.2 _ _ _ xy path.1.zero
    have first := input_generic Z gen₀ va₀ vt₀ gb₀ old lo gg₀
    have last := input_generic Z gen va vt gb stage hi gg₁
    exact iff_of_false (fun a => ((hi.1 _).mp (last.proper _ a).1).2 rfl)
      (fun a => ((lo.1 _).mp (first.proper _ a).1).2 rfl)
  exact leg _ _ ((raw _ _).mpr ⟨(lo.1 _).mpr ⟨hx,hz⟩,xy⟩)

include old stage gen gen₀ gb gb₀ va va₀ vt vt₀ gg₀ gg₁ path sq in
theoremₛ base_filter_leg (sec : Section_d pairs B R B₀ R₀ q Δ) :
    ∀ p v, ent p v Δ → (Ω v ↔ Ξ₀ p) := by
  intro p v pv
  have st := old
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ff,_,_⟩ := st
  obtain_dep ⟨i,_,pi⟩ := ff.2.2 _ (sec.1.input_mem_of_pairMember pv)
  obtain_dep ⟨r,y,pr,ry,iy⟩ := path.2.1 _ _ pi
  obtain rfl := sec.1.1.2 _ _ _ pv pr
  exact (input_column Z gen va vt gb stage gg₁ ry).symm.trans
    ((sq _ _ iy).trans (input_column Z gen₀ va₀ vt₀ gb₀ old gg₀ pi))

include Z hw py ord gen va vt gb stage vp chk inj all onto nat random old ord₀ gen₀
  va₀ vt₀ gb₀ vp₀ ce ei ef nat₀ rand₀ ji jf comm gg₀ path sq co in
theoremₛ star_core_leg :
    ∀ K' H' L' : (Mid).Domain, ∀ K₂' G' : (Ext).Domain, Regular_d Mid A₀' T₀' K' H' (e d) →
      ClosedBook_d Mid (e w) P₀' L' →
      (∀ a, (Mid).mem a K' → ∀ y, Entry_d Ext (j a) y G' ↔
        CoreImage mz ez j (e w) P₀' A₀' L' P' A' a y) →
      (Ext).IsSetFunctionFromTo tar G' (j K') K₂' →
      ∀ X, (Mid).mem X K' → ∀ Y, Entry_d Ext (j X) Y G' →
        (∃ p, Γ₀ p ∧ (Mid).mem p X) → ∃ q, Γ₁ q ∧ (Ext).mem q Y := by
  intro K' H' L' K₂' G' ro book link fnG
  refine core_hit_transfer Z hw py ord gen va vt gb stage vp ι chk inj all enum onto nat random
    path.1 ?_ ?_ old ord₀ gen₀ va₀ vt₀ gb₀ vp₀ e ce ei ef nat₀ rand₀ j ji jf comm gg₀
    (fun _ _ xy => (sq _ _ xy).mpr) ro book link fnG
  · intro U y u uy yu
    obtain_dep ⟨v,uv,yv⟩ := path.2.2 _ _ uy
    exact path.1.function.1.2 _ _ _ yv yu ▸ uv
  intro i y u iy yu s
  obtain_dep ⟨v,l,iv,vl,yl⟩ := path.2.1 _ _ iy
  rw [path.1.function.1.2 _ _ _ yu yl,column_hits Z gen va vt gb stage vl,co _ _ iv]

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
