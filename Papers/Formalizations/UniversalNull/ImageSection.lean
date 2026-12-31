import Formalizations.UniversalNull.OppositeBound
import Formalizations.UniversalNull.UpperImage
import Formalizations.UniversalNull.SectionRepresentative

/-! The full random section of a lifted event is precisely the closed-core interpretation of the old section. No compatibility of section representatives is postulated. -/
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

include Z hw py ord gen va vt gb stage vp chk inj all onto nat random hom cell seen old ord₀ gen₀ va₀ vt₀ gb₀ vp₀ ce ei ef nat₀ rand₀ ji jf comm in
theoremₛ image_section_by_cores (xx : ent X x h)
    (book : ClosedBook_d Mid (e w) P₀' L₀')
    (mx : Meas_d med (e w) P₀' X₀')
    (rep : ∀ s, prev X s ↔ (Mid).mem s A₀' ∧ Almost_d med (e w) P₀' s X₀')
    (core : Cores_d Ext (ι w) P' (j L₀') (j X₀') X') (s : (Ext).Domain) :
    hit x s ↔ (Ext).mem s A' ∧ Almost_d tar (ι w) P' s X' := by
  have hx := hom.function.input_mem_of_pairMember xx
  have hx' := hom.function.output_mem_of_pairMember xx
  constructor
  · intro h
    have st := stage
    obtain_dep ⟨_,_,_,_,_,_,_,step,_,_,_,_,_,_,_,reg,_⟩ := st
    exact ⟨Prefix.fiber_member Z ord step reg gen va gb hx' h,
      upper_image Z hw py ord gen va vt gb stage vp ι chk inj all enum onto nat random hom cell seen old ord₀ gen₀ va₀ vt₀ gb₀ vp₀ e ce ei ef nat₀ rand₀ j ji jf comm xx book mx
        (fun _ h' => ((rep _).mp h').2) core h⟩
  rintro ⟨hs,le⟩
  have st := old
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,src,_⟩ := st
  obtain_dep ⟨Y,neg⟩ := src.imp _ _ hx src.bot_mem
  obtain_dep ⟨y,_,yy⟩ := hom.function.2.2 _ neg.1
  have ny := hom.neg _ _ _ _ xx yy neg
  have zz := preserves_zfc_l ord₀ Z gen₀
  obtainₛ Y₀',cut := ⟪v ∈ P₀' | v ∉ X₀'⟫
  have my := meas_diff mz nat₀ rand₀.2.1.1
    (meas_open mz nat₀ rand₀.2.1.1 (open_of_clopen (CantorMass.full nat₀ P₀'))) mx cut
  have other : ∀ v, prev Y v → Almost_d med (e w) P₀' v Y₀' := fun v =>
    complement_bound Z ord₀ gen₀ va₀ vt₀ gb₀ old e nat₀ rand₀ hx neg mx rep cut
  obtain_dep ⟨Y',cy⟩ := cores ez (ι w) P' (j L₀') (j Y₀')
  have dis := cores_disjoint mz j ji jf nat₀ rand₀.2.1.1 book
    (P' := P') (X' := X') (Y' := Y') (X := X₀') (Y := Y₀')
    (by rw [comm]; exact core) (by rw [comm]; exact cy)
    (fun t tx ty => ((cut t).mp ty).2 tx)
  exact hit_from_opposite Z hw ord gen va vt gb stage ι nat random hx' ny
    (fun _ hv => upper_image Z hw py ord gen va vt gb stage vp ι chk inj all enum onto nat random hom cell seen old ord₀ gen₀ va₀ vt₀ gb₀ vp₀ e ce ei ef nat₀ rand₀ j ji jf comm yy book my
      (fun _ h' => other _ h') cy hv) dis hs le

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
