import Formalizations.UniversalNull.SliceTrace
import Formalizations.UniversalNull.SliceIndependence
import Formalizations.UniversalNull.IntervalKernel
import Formalizations.UniversalNull.ClopenMask

/-! Cutting a retained-bit embedding down to its prefix box gives a complete isomorphism onto the interval. Surjectivity follows by complete generation, with no restriction on names. -/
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
variable {ρ₀ Γ₃ Γ₄ Θ₀ Δ₀ Δ₂ Ξ Ω₄ Ω₅ : M.Domain}
    (track : TrackMap_d pairs w P g D V z Φ Ψ G) (slice : BitSlice_d M w P g U) (us : ent U s Ψ)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate SliceMap_d / sliceMap_m (D V z s G N ρ₀ L) in M using Λ :=
  ⟪BooleanZF.cba_sat_l(N,V,z) ∧ BooleanZF.cbh_sat_l(D,V,z,N,V,z,ρ₀) ∧
    (∀ d, d ∈ N ↔ d ∈ D ∧ entry_sat_l(d,s,V)) ∧
    (∀ x d, entry_sat_l(x,d,ρ₀) ↔ x ∈ D ∧ BooleanZF.meet_sat_d(D,V,x,s,d)) ∧
    BooleanZF.cbh_sat_l(D,V,z,N,V,z,L) ∧ Formula.satisfies_isBijectionFromTo_iff(L,D,N) ∧
    composite_sat_l(G,ρ₀,L)⟫

include hw py onto bs stage part mono track slice us in
theoremₛ slice_map (small : fin Ω) (hi : M.mem i Ω) :
    ∃ N ρ₀ L, SliceMap_d pairs D V z s G N ρ₀ L := by
  obtain_dep ⟨Y₀,L₀,o,src,pos⟩ := bs
  have gen := stage_generated Z hw py src pos stage enum onto
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm,ff,_⟩ := st
  have hs := (cm.2 _ _ us).2.1
  obtain_dep ⟨N,ρ₀,alg,proj,cut,read⟩ := interval_projection Z ba hs
  obtain_dep ⟨L,fl,comp⟩ := compose_graph Z track.1 proj
  have hom := compose_complete Z track.1 proj comp fl
  have inj : M.IsSetInjectionFromTo pairs L D N := by
    apply zero_kernel_injective Z ba alg hom
    intro p pz
    obtain_dep ⟨x,px,xz⟩ := (comp _ _).mp pz
    by_contra nz
    have hp := (part.1 _).mpr ⟨fl.input_mem_of_pairMember pz,nz⟩
    exact slice_independent Z hw py enum onto ⟨Y₀,L₀,o,src,pos⟩ stage part mono small hi
      track slice us hp px ((read _ _).mp xz).2 rfl
  refine ⟨N,ρ₀,L,alg,proj,cut,read,hom,⟨inj,?_⟩,comp⟩
  obtainₛ Q,ran := ⟪ranₛ(L)⟫ via fl.1,fl.2.1
  obtain_dep ⟨M₀,closed,law⟩ := complete_preimage Z proj (complete_image Z ba alg hom ran)
  have all : M.MemberSubset D M₀ := by
    apply gen.2.2.2 _ closed
    · intro p x _ _ px
      obtain_dep ⟨d,_,xd⟩ := proj.function.2.2 _ (ff.output_mem_of_pairMember px)
      exact (law _ _ xd).mpr ((ran _).mpr ⟨x,(comp _ _).mpr ⟨x,track.2.2.1 _ _ px,xd⟩⟩)
    intro W' x wx
    obtain_dep ⟨X,Y,cx,pre,same⟩ := slice_trace Z hw py mono slice (cm.2 _ _ wx).1
    obtain_dep ⟨a,_,xa⟩ := cm.1 _ cx
    obtain_dep ⟨y,hy,yy⟩ := cm.1 _ (bit_clopen Z hw py mono.1 pre cx)
    obtain_dep ⟨d,_,xd⟩ := proj.function.2.2 _ (cm.2 _ _ wx).2.1
    obtain_dep ⟨e,_,ye⟩ := proj.function.2.2 _ hy
    have eq := clopen_mask Z hw py enum onto stage part us wx yy same
      ((read _ _).mp xd).2 ((read _ _).mp ye).2
    exact (law _ _ xd).mpr ((ran _).mpr ⟨a,(comp _ _).mpr
      ⟨y,track.2.2.2 _ _ _ _ pre xa yy,eq.symm ▸ ye⟩⟩)
  intro d hd
  obtain ⟨dd,ds⟩ := (cut _).mp hd
  have fix := (read _ _).mpr ⟨dd,meet_of_le_l pairs ba.order dd hs ds⟩
  obtain_dep ⟨x,xd⟩ := (ran _).mp ((law _ _ fix).mp (all _ dd))
  exact ⟨x,fl.input_mem_of_pairMember xd,xd⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
