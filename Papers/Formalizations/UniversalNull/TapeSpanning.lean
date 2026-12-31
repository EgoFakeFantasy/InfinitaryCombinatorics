import Formalizations.UniversalNull.TapeGeneration
import Formalizations.UniversalNull.TapeChoice

/-! The base and the one-coordinate clopen events generate every full random section. Internal induction and the two-input isomorphism also cover nonstandard finite tuples. -/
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

include hw py onto bs stage part split in
theoremₛ insert_generated (add : ∀ k, M.mem k Ω₁ ↔ M.mem k Ω ∨ k = i)
    (last : Channel_d pairs w Ω₂ w i l)
    (route : ∀ a, M.mem a Ω → ∀ f, Channel_d pairs w Ω₂ w a f →
      ∃ g, Channel_d pairs w Ω₀ w a g ∧ Composite_d M g h f)
    (index : TapeIndex_d M w Ω₁ Ω₂)
    (gen : TapeGenerated_d pairs w P Ω Ω₀ D V z Φ Ψ) :
    TapeGenerated_d pairs w P Ω₁ Ω₂ D V z Φ Ψ := by
  obtain_dep ⟨K₂,H₂,A₂,T₂,t₂,W₂,C₂,S₂,c₂,f₂,D₂,V₂,F₂,E₂,k₂,Ψ₂,Φ₂,two⟩ :=
    random_after_stage Z hw py enum onto stage part
  obtain_dep ⟨r,hom,bij,act⟩ := random_fubini Z enum onto w P B R b K H z A T t W C S c f D V
    F E k Ψ Φ I J C K₂ H₂ z A₂ T₂ t₂ W₂ C₂ S₂ c₂ f₂ D₂ V₂ F₂ E₂ k₂ Ψ₂ Φ₂ h l hw py bs stage part two split
  have st := stage
  have st' := two
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,alg,_,_,cm,_⟩ := st
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm₂,_⟩ := st'
  obtain_dep ⟨j,col,dh,top⟩ := trivial_input Z hw py enum onto alg part two
  obtain_dep ⟨G,track,link⟩ := packed_track Z hw py enum onto stage part two hom bij act col dh
  obtain_dep ⟨s,sh,_,rev⟩ := inverse_complete Z alg ba hom bij
  intro N closed cols cells
  obtain_dep ⟨L,old,read⟩ := complete_preimage Z sh closed
  have sub : M.MemberSubset Ω Ω₁ := fun _ h => (add _).mpr (.inl h)
  have whole : M.MemberSubset D₂ L := by
    refine top.2.2.2 _ old ?_ ?_
    · intro p v _ _ pv
      obtain_dep ⟨x,px,xv⟩ := (link _ _).mp pv
      exact (read _ _ ((rev _ _).mpr xv)).mpr
        (generate_left Z hw py stage split track sub route index gen closed cols cells px)
    intro U v uv
    obtain_dep ⟨W,pull⟩ := bit_pull Z w P l U
    have cu := (cm₂.2 _ _ uv).1
    obtain_dep ⟨x,_,wx⟩ := cm.1 _ (bit_clopen Z hw py split.2.1.1 pull cu)
    exact (read _ _ ((rev _ _).mpr (act.2.2 _ _ _ _ pull uv wx))).mpr
      (cells _ ((add _).mpr (.inr rfl)) _ last _ _ _ cu pull wx)
  intro x hx
  obtain_dep ⟨v,hv,xv⟩ := hom.function.2.2 _ hx
  exact (read _ _ ((rev _ _).mpr xv)).mp (whole _ hv)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate TapeSpanning_d / tapeSpanning_m (Ω w P D V z Φ Ψ) bound in M using Λ :=
  ⟪(∃ i, i ∈ Ω) → ∀ J, keyTapes_sat_l(w,Ω,J) → tapeGenerated_sat_l(w,P,Ω,J,D,V,z,Φ,Ψ)⟫

include hw py onto bs stage in
theoremₛ tape_spanning (small : fin Ω) : TapeSpanning_d pairs Ω w P D V z Φ Ψ := by
  let ρ := (((((((Definable.nilEnv w).push Ψ).push Φ).push z).push V).push D).push P).push w
  let φ : UnarySchema 7 := {code := closedₛ[tapeSpanning_m_freeClosed] tapeSpanning_m}
  have read S : φ.denote ρ S ↔ TapeSpanning_d pairs S w P D V z Φ Ψ :=
    readₛ tapeSpanning_sat_l pairs Z.1 (ρ.push S)
  apply (read Ω).mp
  refine ZF.finite_ind_l pairs zf hw φ ρ ?_ ?_ Ω small
  · intro S empty
    apply (read S).mpr
    rintro ⟨i,hi⟩
    exact (empty _ hi).elim
  intro K i S _ ih add
  apply (read S).mpr
  by_cases had : M.mem i K
  · have eq := Z.1.eq_of_same_members S K (fun j => (add j).trans
      ⟨fun h => h.elim id (fun e => e.symm ▸ had),Or.inl⟩)
    exact eq.symm ▸ (read _).mp ih
  intro _ J tapes
  by_cases ne : ∃ c, M.mem c K
  · obtain_dep ⟨c,hc⟩ := ne
    obtain_dep ⟨h,l,T,split,last,old,route⟩ := key_split Z tapes add had hc
    obtain_dep ⟨I,R,part⟩ := positive_part Z D V z
    exact insert_generated Z hw py enum onto bs stage part split add last route tapes.1
      ((read _).mp ih ⟨c,hc⟩ _ old)
  have single a : M.mem a S ↔ a = i :=
    (add _).trans ⟨fun h => h.elim (fun ha => (ne ⟨a,ha⟩).elim) id,Or.inr⟩
  exact single_generated Z hw py enum onto bs stage single tapes

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
