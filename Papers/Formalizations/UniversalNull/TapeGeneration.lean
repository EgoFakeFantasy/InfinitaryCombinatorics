import Formalizations.UniversalNull.KeyTapes
import Formalizations.UniversalNull.OtherTracks

/-! A closed algebra containing the single-coordinate tests contains the first factor of each binary split. -/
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
variable {Ω Ω₀ Ω₁ Ω₂ Ω₃ : M.Domain}

section
variable (Λ : kpair_convention_l.Interpretation M)
set_predicate ContainsTapes_d / containsTapes_m (w P Ω Ω₀ Ψ N) in M using Λ :=
  ⟪∀ i ∈ Ω, ∀ h, channel_sat_l(w,Ω₀,w,i,h) → ∀ U W x, CantorMass.clopen_sat_l(w,P,U) →
    bitPull_sat_l(w,P,h,U,W) → entry_sat_l(W,x,Ψ) → x ∈ N⟫

set_predicate TapeGenerated_d / tapeGenerated_m (w P Ω Ω₀ D V z Φ Ψ) in M using Λ :=
  ⟪∀ N, Compression.old_sat_l(D,V,z,N) → (∀ p x, entry_sat_l(p,x,Φ) → x ∈ N) →
    containsTapes_sat_l(w,P,Ω,Ω₀,Ψ,N) → D ⊆ N⟫
end

include hw py onto bs stage in
theoremₛ single_generated (single : ∀ a, M.mem a Ω ↔ a = i)
    (keys : KeyTapes_d M w Ω Ω₀) : TapeGenerated_d pairs w P Ω Ω₀ D V z Φ Ψ := by
  obtain_dep ⟨Y,L,o,alg,pp⟩ := bs
  have gen := stage_generated Z hw py alg pp stage enum onto
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,_⟩ := stage
  have hi := (single _).mpr rfl
  obtain_dep ⟨h,ch⟩ := tape_channel Z keys.1 hi
  have unit n (hn : M.mem n w) := (ch.2 _ _).mpr ⟨hn,keys.2 _ hi (fun _ a => (single _).mp a) n hn⟩
  intro N closed cols cells
  apply gen.2.2.2 _ closed (fun _ _ _ _ px => cols _ _ px)
  intro U x ux
  have cu := (cm.2 _ _ ux).1
  refine cells i hi h ch U U x cu ?_ ux
  intro v
  have id (hv : M.mem v P) : BitRead_d M w h v v := by
    refine ⟨(py _).mp hv,?_⟩
    intro n j nj
    rw [ch.1.1.1.2 _ _ _ nj (unit _ (ch.1.1.input_mem_of_pairMember nj))]
  exact ⟨fun hv => ⟨cu.1 _ hv,v,hv,id (cu.1 _ hv)⟩,fun ⟨hv,y,hy,vy⟩ =>
    bit_unique Z ch.1.1 vy (id hv) ▸ hy⟩

include hw py stage split in
theoremₛ generate_left (track : TrackMap_d pairs w P h D V z Φ Ψ G)
    (sub : M.MemberSubset Ω Ω₁)
    (route : ∀ a, M.mem a Ω → ∀ f, Channel_d pairs w Ω₂ w a f →
      ∃ g, Channel_d pairs w Ω₀ w a g ∧ Composite_d M g h f)
    (index : TapeIndex_d M w Ω₁ Ω₂)
    (gen : TapeGenerated_d pairs w P Ω Ω₀ D V z Φ Ψ)
    (closed : Old_d pairs D V z N) (cols : ∀ p x, ent p x Φ → M.mem x N)
    (cells : ContainsTapes_d pairs w P Ω₁ Ω₂ Ψ N) (xy : ent x y G) : M.mem y N := by
  obtain_dep ⟨Q,old,read⟩ := complete_preimage Z track.1 closed
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cm,_⟩ := stage
  refine (read _ _ xy).mp (gen _ old (fun p a pa =>
    (read _ _ (track.2.2.1 _ _ pa)).mpr (cols _ _ pa)) ?_ x
      (track.1.function.input_mem_of_pairMember xy))
  intro i hi m ch U W v cu pre wv
  obtain_dep ⟨n,cn⟩ := tape_channel Z index (sub _ hi)
  obtain_dep ⟨m',ch',comp⟩ := route _ hi _ cn
  obtain rfl := channel_unique Z ch' ch
  obtain_dep ⟨Y,pull⟩ := bit_pull Z w P h W
  have full := bit_pull_compose Z py ch.1.1 split.1.1 comp pre pull
  obtain_dep ⟨u,_,yu⟩ := cm.1 _ (bit_clopen Z hw py cn.1.1 full cu)
  exact (read _ _ (track.2.2.2 _ _ _ _ pull wv yu)).mpr
    (cells _ (sub _ hi) n cn _ _ _ cu full yu)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
