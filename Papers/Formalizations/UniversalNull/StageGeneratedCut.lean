import Formalizations.UniversalNull.StagePath
import Formalizations.UniversalNull.InputRange

/-! Recover the exact intersection with the old algebra from the commuting projection. Clopens and the old cut generate the entire range. -/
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

include hw py onto base old src one two hom inj read lo st img in
theoremₛ stage_generated_cut : IdleGenerated_d pairs E Q Φ₁ H₁ O₁ z Ψ₁ Y := by
  obtain_dep ⟨Δ,sec,id⟩ := src.2.2.2
  have path := input_path_of_square Z one two sec st
  have bs : BooleanStage_d pairs D V := ⟨Q,L,o,closed_algebra Z base old,src.1.1⟩
  have test y : M.mem y Y ↔ InLift_d pairs H₁ O₁ z Φ₁ Ψ₁ Δ y :=
    (img _).trans (in_lift_iff Z hw py two bs one path sec.1 enum onto).symm
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,small,_,_,_,fl,_⟩ := one
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,big,_,_,_,fr,_⟩ := two
  obtain_dep ⟨_,_,_,_,_,_,h,_,pr,s,r,_,corr,send,_⟩ := st
  refine ⟨complete_image Z small big h img,?_,?_,?_⟩
  · intro v ve y vy
    constructor
    · intro vq
      have vd := (src.1.1.1 _).mpr ⟨vq,((src.2.1.1.1 _).mp ve).2⟩
      exact (test _).mpr fun _ _ cols _ => cols _ _ _ ((id _ _).mpr ⟨vd,rfl⟩) vy
    intro hy
    obtain_dep ⟨i,di,vi⟩ := src.2.2.1.1.2.2 _ ve
    obtain_dep ⟨x,_,ix⟩ := fl.2.2 _ di
    have yx := corr _ _ _ _ vi ix vy
    obtain_dep ⟨j,jy⟩ := (img _).mp hy
    have nz : j ≠ z := by
      intro eq
      subst j
      have yz := h.function.1.2 _ _ _ jy h.zero
      exact ((src.2.1.1.1 _).mp ve).2 (inj _ _ _ (yz ▸ ((read _ _).mp vy).2) hom.zero)
    have inI := (r _ _).mpr ⟨(lo.1 _).mpr ⟨h.function.input_mem_of_pairMember jy,nz⟩,jy⟩
    obtain rfl := pr.1.1.2 _ _ _ (s.2.1 _ _ inI) yx
    have ii := (id _ _).mpr ⟨di,rfl⟩
    obtain_dep ⟨t,_,it⟩ := fr.2.2 _ (sec.1.output_mem_of_pairMember ii)
    have eq := s.1.1.2 _ _ _ (send _ sec _ _ _ _ ii ix it) inI
    have ev := inj _ _ _ ((read _ _).mp vy).2 (eq ▸ ((read _ _).mp it).2)
    exact ev.symm ▸ ((src.1.1.1 _).mp di).1
  · exact fun _ _ ux => (test _).mpr fun _ _ _ events => events _ _ ux
  intro N closed cols events y hy
  refine (test _).mp hy N closed ?_ events
  intro i v x iv vx
  obtain ⟨di,rfl⟩ := (id _ _).mp iv
  exact cols _ _ (fr.input_mem_of_pairMember vx) ((src.1.1.1 _).mp di).1 vx

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
