import Formalizations.UniversalNull.StageGeneratedCut
import Formalizations.UniversalNull.AmbientPaths

/-! Every cut is lifted inside the same full random extension. This works for arbitrary old cuts even without a price extension to the ambient top. -/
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
open Forest Insertion Samples BooleanZF Compression Support
open Samples.Pricing RandomInput
variable {Φ Ψ Λ Φ₁ Ψ₁ Λ₁ Δ y₁ B₁ G₁ H₁ N₁ O₁ ι H' U' D' V' b' q' J' V₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (base : Cba_d pairs U L o) (old : Old_d pairs U L o Q)
    (src : OrderPair_d pairs L o Q U D V b E J c q)
    (one : RandomStage_d pairs w P D V b K B z A T t W C S y f H O G N k Ψ Φ)
    (two : RandomStage_d pairs w P E J c K₁ B₁ z A₁ T₁ t₁ W₁ X R y₁ g H₁ O₁ G₁ N₁ l Ψ₁ Φ₁)
    (hom : Cbh_d pairs U L o H₁ O₁ z ι) (inj : ∀ i j y, ent i y ι → ent j y ι → i = j)
    (read : ∀ i y, ent i y Φ₁ ↔ M.mem i E ∧ ent i y ι)
    (lo : PositivePart_d M H O z a V₂)
    (hi : PositivePart_d M H₁ O₁ z a₁ J₂)
    (st : StableRandom_d pairs w D V b E J q C H O Φ Ψ X H₁ O₁ Φ₁ Ψ₁ z a a₁ F p I)
    (img : ∀ x, M.mem x Y ↔ ∃ i, ent i x F)

include hw py onto in
theoremₛ random_on_carrier (alg : Cba_d pairs U L o) (part : PositiveCarrier_d pairs U L o E J c)
    (empty : ∀ x, ¬ M.mem x z) :
    ∃ K B A T t W C S y f H O G N k Ψ Φ, RandomStage_d pairs w P E J c K B z A T t W C S y f H O G N k Ψ Φ := by
  have oe := part_order Z alg (fun _ h => h) part.1
  obtain_dep ⟨K,B,z',fam,emp,rel,ba⟩ := ropen_completion_l zf oe
  have eq := Z.1.eq_of_same_members z' z (fun x => iff_of_false (emp x) (empty x))
  subst z'
  exact ⟨K,B,random_stage Z hw py oe part.2.2.1 part.2.2.2 ⟨fam,emp,rel⟩ ba enum onto⟩

include hw py onto base old two hom inj read in
theoremₛ random_cut (part : PositiveCarrier_d pairs U L o E J c) :
    ∃ Y, IdleGenerated_d pairs E Q Φ₁ H₁ O₁ z Ψ₁ Y ∧
      PathMap_d pairs w L o Q U O₁ z Y H₁ ι ∧
      (∀ i x, ent i x ι → M.mem i Q → M.mem x Y) ∧
      (PricesOver_d pairs w L o Q U → PricesOver_d pairs w O₁ z Y H₁) := by
  have top := whole_old Z U L o
  have live : ∃ x, M.mem x U ∧ x ≠ o := ⟨c,(part.1.1 _).mp part.2.2.1⟩
  obtain_dep ⟨D,V,b,ps⟩ := positive_carrier Z base old live
  obtain_dep ⟨q,pr⟩ := cut_adjoint Z base old top old.1 ps part
  have src : OrderPair_d pairs L o Q U D V b E J c q := ⟨ps,part,pr⟩
  have stg := two
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,reg,big,_⟩ := stg
  obtain_dep ⟨K,B,A,T,t,W,C,S,y,f,H,O,G,N,k,Ψ,Φ,one⟩ :=
    random_on_carrier Z hw py enum onto (closed_algebra Z base old) ps reg.2.1
  obtain_dep ⟨a,V₂,lo⟩ := positive_part Z H O z
  obtain_dep ⟨a₁,J₂,hi⟩ := positive_part Z H₁ O₁ z
  obtain_dep ⟨F,p,I,st⟩ := stable_random Z hw py enum onto pr.1 one two lo.1 hi.1
  have h := st.2.2.2.2.2.2.1
  obtainₛ Y,img := ⟪ranₛ(F)⟫ via h.function.1,h.function.2.1
  have gen := stage_generated_cut Z hw py enum onto base old src one two hom inj read lo st img
  have path := stage_path Z hw enum onto base old src one two hom inj read lo hi st img
  refine ⟨Y,gen,path,?_,prices_forward Z base old top old.1 big gen.1 (whole_old Z H₁ O₁ z)
    enum onto live path⟩
  intro i x ix iq
  by_cases eq : i = o
  · subst i
    rw [hom.function.1.2 _ _ _ ix hom.zero]
    exact (closed_algebra Z big gen.1).bot_mem
  have ie := (part.1.1 _).mpr ⟨old.1 _ iq,eq⟩
  exact (gen.2.1 _ ie _ ((read _ _).mpr ⟨ie,ix⟩)).mp iq

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
