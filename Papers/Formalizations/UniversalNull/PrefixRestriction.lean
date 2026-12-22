import Formalizations.UniversalNull.OffsetBits
import Formalizations.UniversalNull.SliceMap
import Formalizations.UniversalNull.TrackMap

/-! Pullback by prefix attachment on a full random input. The kernel is exactly the ideal disjoint from the chosen cylinder, including for sections added by the base forcing. -/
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
local_alias "plus" => M.IsOrdinalAddition pairs
variable (hn : M.mem n w) (ha : M.mem a P)
    (shift : ∀ i j, ent i j g ↔ M.mem i w ∧ plus j n i) (cap : Tube_d M P n a U)
variable {ρ₀ : M.Domain} (us : ent U s Ψ)

variable (Λ : kpair_convention_l.Interpretation M) in
set_predicate PrefixRestriction_d / prefixRestriction_m (w P n a D V z Φ Ψ s η) in M using Λ :=
  ⟪BooleanZF.cbh_sat_l(D,V,z,D,V,z,η) ∧
    (∀ p x, entry_sat_l(p,x,Φ) → entry_sat_l(x,x,η)) ∧
    (∀ Y X y x, Prefix.pull_sat_l(w,P,n,a,Y,X) → entry_sat_l(Y,y,Ψ) → entry_sat_l(X,x,Ψ) →
      entry_sat_l(y,x,η)) ∧
    ∀ y ∈ D, entry_sat_l(y,z,η) ↔ BooleanZF.meet_sat_d(D,V,y,s,z)⟫

include hw py hn shift cap in
theoremₛ cylinder_trace (cx : M.MemberSubset X P) (cy : M.MemberSubset Y P)
    (pull : Prefix.Pull_d pairs w P n a Y X) (pre : BitPull_d M w P g X W) :
    ∀ t, M.mem t U → (M.mem t W ↔ M.mem t Y) := by
  obtain_dep ⟨A,img⟩ := Prefix.slice_exists Z w P n a X
  intro t ht
  rw [offset_trace Z py shift cap cx img pre t ht,img t]
  obtain ⟨hp,agree⟩ := (cap t).mp ht
  constructor
  · rintro ⟨_,x,hx,ax⟩
    obtain_dep ⟨_,u,hu,au⟩ := (pull x).mp hx
    exact (Prefix.unique Z hw py hn (cy _ hu) hp au ax) ▸ hu
  intro hy
  obtain_dep ⟨x,hx,ax⟩ := Prefix.strip Z hw py agree
  exact ⟨hp,x,(pull _).mpr ⟨hx,t,hy,ax⟩,ax⟩

include hw py onto bs stage part hn ha cap us in
theoremₛ prefix_restriction :
    ∃ η, PrefixRestriction_d pairs w P n a D V z Φ Ψ s η := by
  have st := stage
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ba,_,_,cm,ff,_⟩ := st
  obtain_dep ⟨m,sm,hm⟩ := hw.1.2 _ hn
  have small : fin m := ⟨m,hm,CantorMass.refl Z m⟩
  obtain_dep ⟨g,mono,shift⟩ := offset_bits Z hw hn
  obtain_dep ⟨G,track⟩ := free_track Z hw py enum onto bs stage mono small sm.predecessor_mem
  have slice := offset_slice Z hw hn ha shift cap
  obtain_dep ⟨N,ρ₀,L,alg,proj,_,cut,hom,bij,comp⟩ :=
    slice_map Z hw py enum onto bs stage part mono track slice us small sm.predecessor_mem
  obtain_dep ⟨R',inv,_,rev⟩ := inverse_complete Z ba alg hom bij
  obtain_dep ⟨η,fη,rule⟩ := compose_graph Z proj inv
  refine ⟨η,compose_complete Z proj inv rule fη,?_,?_,?_⟩
  · intro p x px
    obtain_dep ⟨d,_,xd⟩ := proj.function.2.2 _ (ff.output_mem_of_pairMember px)
    exact (rule _ _).mpr ⟨d,xd,(rev _ _).mpr ((comp _ _).mpr ⟨x,track.2.2.1 _ _ px,xd⟩)⟩
  · intro Y X y x pull yy xx
    have cx := (cm.2 _ _ xx).1
    obtain_dep ⟨W,pre⟩ := bit_pull Z w P g X
    obtain_dep ⟨v,hv,wv⟩ := cm.1 _ (bit_clopen Z hw py mono.1 pre cx)
    obtain_dep ⟨d,_,vd⟩ := proj.function.2.2 _ hv
    obtain_dep ⟨e,_,ye⟩ := proj.function.2.2 _ (cm.2 _ _ yy).2.1
    have same := cylinder_trace Z hw py hn shift cap cx.1 (cm.2 _ _ yy).1.1 pull pre
    have eq := clopen_mask Z hw py enum onto stage part us wv yy same
      ((cut _ _).mp vd).2 ((cut _ _).mp ye).2
    exact (rule _ _).mpr ⟨e,ye,(rev _ _).mpr ((comp _ _).mpr
      ⟨v,track.2.2.2 _ _ _ _ pre xx wv,eq ▸ vd⟩)⟩
  intro y hy
  rw [rule]
  constructor
  · rintro ⟨d,yd,dz⟩
    have eq := hom.function.1.2 _ _ _ ((rev _ _).mp dz) hom.zero
    exact eq ▸ ((cut _ _).mp yd).2
  exact fun meet => ⟨z,(cut _ _).mpr ⟨hy,meet⟩,inv.zero⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
