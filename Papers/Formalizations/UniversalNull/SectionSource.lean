import Formalizations.UniversalNull.SectionQuotes
import Formalizations.UniversalNull.SectionExtension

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
variable {B₀ R₀ K₃ H₀ C₀ S₀ f₀ F₀ G₀ k₀ : M.Domain}

variable (I₀ : kpair_convention_l.Interpretation M) in
set_predicate SectionSource_d / sectionSource_m (w P B R D V z Φ Ψ Δ x) in M using I₀ :=
  ⟪∃ B₀ R₀ b₀ K₃ H₀ o A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁ q h X,
    randomStage_sat_l(w,P,B₀,R₀,b₀,K₃,H₀,o,A₀,T₀,t₀,W₀,C₀,S₀,c₀,f₀,K₀,E₀,F₀,G₀,k₀,Ψ₁,Φ₁) ∧
    Insertion.projection_sat_l(B,R,B₀,R₀,q) ∧ section_sat_l(B,R,B₀,R₀,q,Δ) ∧
    BooleanZF.cbh_sat_l(K₀,E₀,o,D,V,z,h) ∧
    (∀ p v i u, entry_sat_l(p,v,Δ) → entry_sat_l(p,i,Φ₁) → entry_sat_l(v,u,Φ) → entry_sat_l(i,u,h)) ∧
    (∀ U i u, entry_sat_l(U,i,Ψ₁) → entry_sat_l(U,u,Ψ) → entry_sat_l(i,u,h)) ∧
    entry_sat_l(X,x,h)⟫

include Z hw py ord gen va vt gb stage vp chk inj all onto nat random in
theoremₛ quotes_over
    (old : RandomStage_d pairs w P B₀ R₀ b₀ K₃ H₀ o A₀ T₀ t₀ W₀ C₀ S₀ c₀ f₀ K₀ E₀ F₀ G₀ k₀ Ψ₁ Φ₁)
    (pq : Projection_d pairs B R B₀ R₀ q)
    (sec : Section_d pairs B R B₀ R₀ q Δ)
    (hom : BooleanZF.Cbh_d pairs K₀ E₀ o D V z h)
    (first : ∀ p v i u, ent p v Δ → ent p i Φ₁ → ent v u Φ → ent i u h)
    (second : ∀ U i u, ent U i Ψ₁ → ent U u Ψ → ent i u h)
    (xx : ent X x h) :
    SectionQuotes Z ord gen ι w P x A' P' (LiftQuote M B₀ R₀ b₀ k₀ t₀ A₀ W₀ X Δ) := by
  let Ω₀ := projected M B₀ R₀ q Ω
  have st := old
  obtain_dep ⟨ord₀,hb₀,top₀,_,_,names,_,_,_,_,_,_,_,_,_,_,_,_,_,cp,fc,_⟩ := st
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cells,cols,_⟩ := st
  have gs : Generic_d M B₀ R₀ B₀ Ω₀ := project_generic Z ord₀ pq gen
  obtain_dep ⟨r,gr⟩ := gs.inhabited
  have gb₀ := gs.upward _ _ gr hb₀ (top₀ _ (gs.proper _ gr).1)
  have projects (p) : Ω₀ p ↔ ∃ v, ent p v Δ ∧ Ω v := by
    change projected M B₀ R₀ q Ω p ↔ _
    rw [← section_pull Z ord₀ sec gen]
    exact Iff.rfl
  have seen (p i u) (pi : ent p i Φ₁) (iu : ent i u h) (s : (Ext).Domain) :
      hit u s ↔ (Ext).mem s A' ∧ Ω₀ p := by
    obtain_dep ⟨v,hv,pv⟩ := sec.1.2.2 p (fc.input_mem_of_pairMember pi)
    obtain_dep ⟨d,_,vd⟩ := cols.2.2 _ hv
    have eq := hom.function.1.2 _ _ _ iu (first _ _ _ _ pv pi vd)
    rw [eq,column_hits Z gen va vt gb stage vd,projects p]
    exact and_congr Iff.rfl ⟨fun h => ⟨v,pv,h⟩,fun ⟨v',pv',h⟩ =>
      (sec.1.1.2 _ _ _ pv' pv) ▸ h⟩
  have cell (U i u) (ui : ent U i Ψ₁) (iu : ent i u h) : ent U u Ψ := by
    obtain_dep ⟨v,_,uv⟩ := cells.1 _ (cp.2 _ _ ui).1
    rw [hom.function.1.2 _ _ _ iu (second _ _ _ ui uv)]
    exact uv
  obtain_dep ⟨e,ce,ei,ef,j,ji,jf,comm,_⟩ := section_extension Z ord₀ ord pq hb₀ top₀ gen sec gb ι chk
  obtain_dep ⟨A₀',va₀⟩ := name_value_l (R := R₀) (z := B₀) (U := Ω₀) names.1
  obtain_dep ⟨T₀',vt₀⟩ := name_value_l (R := R₀) (z := B₀) (U := Ω₀) names.2.1
  obtain_dep ⟨P₀',vp₀⟩ := name_value_l (R := R₀) (z := B₀) (U := Ω₀) names.2.2.1
  have nat₀ := (checked_law Z (preserves_zfc_l ord₀ Z gs) e ei ef hw py).1
  have rand₀ := Prefix.read_full_random Z ord₀ gs e hw py names ei ef hb₀ gb₀ va₀ vt₀ vp₀
  exact section_with_quotes Z hw py ord gen va vt gb stage vp ι chk inj all enum onto nat random hom cell seen old ord₀ gs
    va₀ vt₀ gb₀ vp₀ e ce ei ef nat₀ rand₀ j ji jf comm xx projects

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
