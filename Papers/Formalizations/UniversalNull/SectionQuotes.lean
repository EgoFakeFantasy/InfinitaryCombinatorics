import Formalizations.UniversalNull.CellQuote
import Formalizations.UniversalNull.ImageSection

/-! Each strict clopen approximation in the source can be held in place by one source condition. At the target this constrains the same event at every precision. -/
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

def LiftQuote (M : Structure.{u}) (B R b k t A W X Δ n U v : M.Domain) : Prop :=
  ∃ p, Entry_d M p v Δ ∧ CellQuote_d M B R b k t A W X n U p

def OnSection (w x : M.Domain) (A' P' X' : (Ext).Domain) : Prop :=
  Meas_d tar (ι w) P' X' ∧
    ∀ s, hit x s ↔ (Ext).mem s A' ∧ Almost_d tar (ι w) P' s X'

def AtPrecision (w P n U : M.Domain) (P' X' : (Ext).Domain) : Prop :=
  ∃ V, CloseClopen_d tar (ι w) P' (ι n) X' V ∧
    ∀ y, M.mem y P → ((Ext).mem (ι y) V ↔ M.mem y U)

def SectionQuotes (w P x : M.Domain) (A' P' : (Ext).Domain)
    (offer : M.Domain → M.Domain → M.Domain → Prop) : Prop :=
  (∃ Y, OnSection Z ord gen ι w x A' P' Y ∧ ∀ n, M.mem n w →
    ∃ U v, Clopen_d M w P U ∧ Ω v ∧ offer n U v ∧ AtPrecision Z ord gen ι w P n U P' Y) ∧
  ∀ n U v, M.mem n w → Clopen_d M w P U → Ω v → offer n U v →
    ∃ Y, OnSection Z ord gen ι w x A' P' Y ∧ AtPrecision Z ord gen ι w P n U P' Y

include Z hw py ord gen va vt gb stage vp chk inj all onto nat random hom cell seen old ord₀ gen₀ va₀ vt₀ gb₀ vp₀ ce ei ef nat₀ rand₀ ji jf comm in
theoremₛ section_with_quotes (xx : ent X x h)
    (projects : ∀ p, Ξ₀ p ↔ ∃ v, ent p v Δ ∧ Ω v) :
    SectionQuotes Z ord gen ι w P x A' P' (LiftQuote M B₀ R₀ b₀ k₀ t₀ A₀ W₀ X Δ) := by
  obtain_dep ⟨L₀',book⟩ := closed_book mz (e w) P₀'
  have nw : (Ext).IsOmega (j (e w)) := by rw [comm]; exact nat
  have power : (Ext).IsPowerSetOf P' (j (e w)) := by rw [comm]; exact random.2.1.1
  have hx := hom.function.input_mem_of_pairMember xx
  have lift (Y : (Mid).Domain) (my : Meas_d med (e w) P₀' Y)
      (rep : ∀ s, prev X s ↔ (Mid).mem s A₀' ∧ Almost_d med (e w) P₀' s Y) :
      ∃ Y', OnSection Z ord gen ι w x A' P' Y' ∧
        ∀ n U V, M.mem n w → Clopen_d M w P U → Expand_d Mid (e w) P₀' (e U) V →
          CloseClopen_d med (e w) P₀' (e n) Y V → AtPrecision Z ord gen ι w P n U P' Y' := by
    obtain_dep ⟨Y',cy⟩ := cores ez (j (e w)) P' (j L₀') (j Y)
    have my' := core_meas mz ez j ji jf nat₀ rand₀.2.1.1 nw power book cy my
    have cy' := cy
    rw [comm w] at my' cy'
    refine ⟨Y',⟨my',image_section_by_cores Z hw py ord gen va vt gb stage vp ι chk inj all enum onto nat random hom cell seen old ord₀ gen₀ va₀ vt₀ gb₀ vp₀ e ce ei ef nat₀ rand₀ j ji jf comm xx book my rep cy'⟩,?_⟩
    intro n U V hn clU exp close
    obtain_dep ⟨V',est,tr⟩ := core_close_clopen mz nat₀ rand₀.2.1.1 ez j ji jf nw power book
      cy ((image_member_l e ei ef).mpr hn) close
    rw [comm w,comm n] at est
    have dense := ((checked_law Z mz e ei ef hw py).2 P₀' rand₀.2.1.1).1
    have oldtr := (expand_clopen mz nat₀ dense (check_clopen e ei ef clU) exp).2
    refine ⟨V',est,?_⟩
    intro y hy
    have mem := (image_member_l e ei ef).mpr hy
    rw [← comm y]
    exact (tr _ (dense.1 _ mem)).trans ((oldtr _ mem).trans (image_member_l e ei ef))
  constructor
  · obtain_dep ⟨Y,my,rep⟩ := section_rep Z ord₀ gen₀ va₀ vt₀ gb₀ old e ce ei ef nat₀ rand₀ hx
    obtain_dep ⟨Y',read,pass⟩ := lift Y my rep
    refine ⟨Y',read,?_⟩
    intro n hn
    obtain_dep ⟨O,V,err,cv,out⟩ := my.2 _ ((image_member_l e ei ef).mpr hn)
    obtain_dep ⟨U,cl,tr⟩ := old_clopen Z mz e ei ef hw nat₀ py rand₀.2.1.1 cv
    have dense := ((checked_law Z mz e ei ef hw py).2 P₀' rand₀.2.1.1).1
    have exp : Expand_d Mid (e w) P₀' (e U) V := by
      apply expand_unique mz nat₀ dense cv
      intro t
      constructor
      · intro h
        obtain ⟨a,ha,rfl⟩ := (ef _ _).mp h
        exact ⟨(image_member_l e ei ef).mpr (cl.1 _ ha),(tr _ (cl.1 _ ha)).mpr ha⟩
      rintro ⟨hp,h⟩
      obtain ⟨a,ha,rfl⟩ := (ef _ _).mp hp
      exact (image_member_l e ei ef).mpr ((tr _ ha).mp h)
    have close : CloseClopen_d med (e w) P₀' (e n) Y V := ⟨cv,O,err,out⟩
    obtain_dep ⟨p,gp,quote⟩ := (cell_quote_truth Z ord₀ gen₀ va₀ old vp₀ e ce ei ef hx n U).mpr
      ⟨Y,V,my,rep,exp,close⟩
    obtain_dep ⟨v,pv,gv⟩ := (projects p).mp gp
    exact ⟨U,v,cl,gv,⟨p,pv,quote⟩,pass n U V hn cl exp close⟩
  rintro n U v hn cl gv ⟨p,pv,quote⟩
  obtain_dep ⟨Y,V,my,rep,exp,close⟩ := (cell_quote_truth Z ord₀ gen₀ va₀ old vp₀ e ce ei ef hx n U).mp
    ⟨p,(projects p).mpr ⟨v,pv,gv⟩,quote⟩
  obtain_dep ⟨Y',read,pass⟩ := lift Y my rep
  exact ⟨Y',read,pass n U V hn cl exp close⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
