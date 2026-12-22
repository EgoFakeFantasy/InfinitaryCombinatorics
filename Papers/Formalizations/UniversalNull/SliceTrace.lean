import Formalizations.UniversalNull.OmittedBits

/-! After fixing omitted positions, each clopen has a clopen trace on the retained bits. Use a retraction to bound the internal finite support of the trace. -/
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
open Forest Insertion Samples
open RandomInput BooleanZF
variable {Φ Ψ Δ Θ Φ₁ Ψ₁ Δ₁ Θ₁ H₁ N₁ B₁ : M.Domain}
    {b₂ H₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ k₂ Ψ₂ Φ₂ z₂ I₂ J₂ : M.Domain}
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (bs : BooleanStage_d pairs B R)
    (stage : RandomStage_d pairs w P B R b K H z A T t W C S c f D V F E k Ψ Φ)
    (part : PositivePart_d M D V z I J)
    (stage₂ : RandomStage_d pairs w P I J b₂ K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂)
    (split : BitSplit_d pairs w h l)
open Prefix
variable (part₂ : PositivePart_d M D₂ V₂ z I₂ J₂)
open Support Compression
variable {Γ₀ Γ₁ Γ₂ : M.Domain}
variable {π : M.Domain}
variable {Ω Ω₀ Ω₁ Ω₂ Ω₃ Γ G₀ G₁ G₂ : M.Domain}
    (mono : M.IsSetInjectionFromTo pairs g w w)

include mono py in
theoremₛ fill_slice (slice : BitSlice_d M w P g U) (hv : M.mem v P) :
    ∃ y, M.mem y U ∧ BitRead_d M w g y v := by
  obtain_dep ⟨x,hx⟩ := slice.2.1
  obtainₛ y,cut := ⟪j ∈ w | (∃ i ∈ v, entry_sat_l(i,j,g)) ∨ (j ∈ x ∧ ¬ ∃ i, entry_sat_l(i,j,g))⟫
  have sw : M.MemberSubset y w := fun _ h => ((cut _).mp h).1
  refine ⟨y,slice.2.2.1 _ hx _ ((py _).mpr sw) ?_,(py _).mp hv,?_⟩
  · intro j hj no
    refine ⟨fun h => (cut _).mpr ⟨hj,Or.inr ⟨h,no⟩⟩,?_⟩
    intro h
    rcases ((cut _).mp h).2 with ⟨i,_,ij⟩ | h'
    · exact (no ⟨i,ij⟩).elim
    exact h'.1
  intro i j ij
  refine ⟨?_,fun h => (cut _).mpr ⟨mono.1.output_mem_of_pairMember ij,Or.inl ⟨i,h,ij⟩⟩⟩
  intro h
  rcases ((cut _).mp h).2 with ⟨a,ha,aj⟩ | ⟨_,no⟩
  · exact mono.2 _ _ _ aj ij ▸ ha
  exact (no ⟨i,ij⟩).elim

include Z py in
theoremₛ fill_unique (slice : BitSlice_d M w P g U) (hx : M.mem x U) (hy : M.mem y U)
    (xv : BitRead_d M w g x v) (yv : BitRead_d M w g y v) : x = y := by
  apply Z.1.eq_of_same_members
  intro j
  by_cases hj : M.mem j w
  · by_cases ex : ∃ a, ent a j g
    · obtain_dep ⟨a,aj⟩ := ex
      exact (xv.2 _ _ aj).trans (yv.2 _ _ aj).symm
    exact slice.2.2.2 _ hx _ hy _ hj ex
  exact iff_of_false (fun h => hj ((py _).mp (slice.1.1 _ hx) _ h))
    (fun h => hj ((py _).mp (slice.1.1 _ hy) _ h))

include hw py mono in
theoremₛ slice_trace (slice : BitSlice_d M w P g U) (cl : Clopen_d M w P W) :
    ∃ X Y, Clopen_d M w P X ∧ BitPull_d M w P g X Y ∧
      ∀ x, M.mem x U → (M.mem x W ↔ M.mem x Y) := by
  obtainₛ X,read := ⟪v ∈ P | ∃ x ∈ U, x ∈ W ∧ bitRead_sat_l(w,g,x,v)⟫
  obtain_dep ⟨Y,pre⟩ := bit_pull Z w P g X
  refine ⟨X,Y,⟨fun _ h => ((read _).mp h).1,?_⟩,pre,?_⟩
  · obtain_dep ⟨n,hn,dec⟩ := cl.2
    obtain_dep ⟨r,fr,rev⟩ := bit_retraction Z mono hn
    obtain_dep ⟨D,rng⟩ := bit_range Z fr n
    have nw := (hw.isOrdinal kp).transitive.memberSubset hn
    obtain_dep ⟨m,hm,dm⟩ := ZF.finite_nat_bound_l pairs zf hw
      (bit_range_fin Z hw fr nw ⟨n,hn,refl Z n⟩ rng) (bit_range_sub Z fr rng)
    refine ⟨m,hm,?_⟩
    intro u hu v hv agree
    obtain_dep ⟨_,x,hx,xw,xu⟩ := (read _).mp hu
    obtain_dep ⟨y,hy,yv⟩ := fill_slice Z py mono slice hv
    refine (read _).mpr ⟨hv,y,hy,dec _ xw _ (slice.1.1 _ hy) ?_,yv⟩
    intro j hj
    by_cases ex : ∃ i, ent i j g
    · obtain_dep ⟨i,ij⟩ := ex
      have im := dm i ((rng _).mpr ⟨j,hj,rev _ _ ij⟩)
      exact (xu.2 _ _ ij).trans ((agree _ im).trans (yv.2 _ _ ij).symm)
    exact slice.2.2.2 _ hx _ hy _ (nw _ hj) ex
  intro x hx
  obtain_dep ⟨v,xv⟩ := bit_read Z mono.1 x
  rw [bit_hit Z mono.1 pre (slice.1.1 _ hx) xv]
  refine ⟨fun h => (read _).mpr ⟨(py _).mpr xv.1,x,hx,h,xv⟩,?_⟩
  intro h
  obtain_dep ⟨_,y,hy,yw,yv⟩ := (read _).mp h
  exact fill_unique Z py slice hy hx yv xv ▸ yw

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
