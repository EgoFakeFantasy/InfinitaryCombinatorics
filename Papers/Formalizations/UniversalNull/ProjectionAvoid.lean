import Formalizations.UniversalNull.SharedProjection
import Formalizations.UniversalNull.FiniteRectangles

/-! A positive intersection below a first-coordinate column forces that column to contain a positive two-source rectangle. -/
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

/- A two-source rectangle is read as a pair of compatible conditions.
The implication has to hold for every common extension of the pair. -/
variable (M : Structure.{u}) in
set_predicate HasRectangle_d / hasRectangle_m (B R Δ Θ p) in M :=
  ⟪∃ i j u v l, entry_sat_l(i,u,Δ) ∧ entry_sat_l(j,v,Θ) ∧ l ∈ B ∧
     entry_sat_l(l,u,R) ∧ entry_sat_l(l,v,R) ∧
     ∀ t ∈ B, entry_sat_l(t,u,R) → entry_sat_l(t,v,R) → entry_sat_l(t,p,R)⟫

theoremₛ le_of_dense_compatible (bs : BooleanStage_d pairs B R)
    (hp : M.mem p B) (hq : M.mem q B)
    (test : ∀ t, M.mem t B → ent t p R → Cmp_d M B R B t q) : ent p q R := by
  obtain_dep ⟨A,S,z,alg,pos⟩ := bs
  have pa := ((pos.1 _).mp hp).1
  have qa := ((pos.1 _).mp hq).1
  obtainₛ I,one := ⟪{q}⟫
  refine (pos.2 _ _).mpr ⟨hp,hq,cover_le Z alg (I := I) pa qa
    (fun _ h => ((one _).mp h).symm ▸ alg.order.refl _ qa) ?_
    (fun _ h => ((one _).mp h).symm ▸ qa)⟩
  rintro t ⟨ta,nz,tp⟩
  have ht := (pos.1 _).mpr ⟨ta,nz⟩
  obtain_dep ⟨s,st,sq⟩ := test t ht ((pos.2 _ _).mpr ⟨ht,hp,tp⟩)
  obtain ⟨sa,sn⟩ := (pos.1 _).mp st.1
  exact ⟨q,(one _).mpr rfl,s,⟨sa,sn,((pos.2 _ _).mp st.2.2).2.2⟩,((pos.2 _ _).mp sq).2.2⟩

include hw py stage onto in
theoremₛ rectangle_in_column (bs : BooleanStage_d pairs B R)
    (sx : SectionSource_d pairs w P B R D V z Φ Ψ Δ x)
    (sy : SectionSource_d pairs w P B R D V z Φ Ψ Θ y)
    (m : BooleanZF.Meet_d pairs D V x y d) (nz : d ≠ z)
    (pq : ent p q Φ) (dq : ent d q V) : HasRectangle_d M B R Δ Θ p := by
  have st := stage
  obtain_dep ⟨ord,_,_,_,_,_,_,_,_,_,_,_,_,pr,_,reg,_,_,_,_,_,col,_⟩ := st
  obtain_dep ⟨a,ad⟩ := nonempty_open Z reg nz
  obtain_dep ⟨r,_,ar⟩ := pr.1.2.2 a ((((reg.1 _).mp m.1).1 a ad).1)
  obtain_dep ⟨i,j,u,v,l,iu,jv,hl,_,lu,lv,down⟩ :=
    shared_projection Z enum onto w P B R b K H z A T t W C S c f D V F E k Ψ Φ Δ Θ x y d
      hw py stage sx sy m a ad r ar
  refine ⟨i,j,u,v,l,iu,jv,hl,lu,lv,?_⟩
  intro s hs su sv
  have pc := col _ _ pq
  have hu := (source_mem Z sx).2 i u iu
  have hv := (source_mem Z sy).2 j v jv
  apply le_of_dense_compatible Z bs hs pc.1
  intro t ht ts
  obtain_dep ⟨a',ad',r',ar',rt⟩ :=
    down t ht (ord.trans _ _ _ ht hs hu ts su) (ord.trans _ _ _ ht hs hv ts sv)
  have hr := pr.1.output_mem_of_pairMember ar'
  obtain_dep ⟨g,gr,gp⟩ := (pc.2.2 _ _ ar').2 (((reg.2.2 _ _).mp dq).2.2 _ ad')
  exact ⟨g,⟨gr.1,gr.2.1,ord.trans _ _ _ gr.1 hr ht gr.2.2 rt⟩,gp⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
