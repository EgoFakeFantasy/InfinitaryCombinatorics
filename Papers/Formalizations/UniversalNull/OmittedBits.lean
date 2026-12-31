import Formalizations.UniversalNull.BitSplit
import Formalizations.UniversalNull.RandomStage
import Formalizations.UniversalNull.OpenPart

/-! A slice fixes precisely the bits omitted by an injection. With a fresh infinite reserve its pullback is a nonempty clopen on the complementary track. -/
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
open Forest Insertion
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

section
variable (M : Structure.{u})
set_predicate SameOff_d / sameOff_m (w g x y) in M :=
  ⟪∀ j ∈ w, (¬ ∃ i, entry_sat_l(i,j,g)) → (j ∈ x ↔ j ∈ y)⟫

set_predicate FreeOff_d / freeOff_m (w P g U) in M :=
  ⟪∀ x ∈ U, ∀ y ∈ P, SameOff_d(w,g,x,y) → y ∈ U⟫

set_predicate BitSlice_d / bitSlice_m (w P g U) in M :=
  ⟪CantorMass.clopen_sat_l(w,P,U) ∧ (∃ x, x ∈ U) ∧ FreeOff_d(w,P,g,U) ∧
    ∀ x ∈ U, ∀ y ∈ U, SameOff_d(w,g,x,y)⟫
end

include mono in
theoremₛ bit_retraction (hi : M.mem i w) :
    ∃ r, fn r w w ∧ ∀ a b, ent a b g → ent b a r := by
  obtainₛ r,fr,read := ⟪b ∈ w ↦ a ∈ w | entry_sat_l(a,b,g) ∨
    ((¬ ∃ t, entry_sat_l(t,b,g)) ∧ a = i)⟫ using pairs
  case total =>
    intro b _
    by_cases ex : ∃ t, ent t b g
    · obtain_dep ⟨t,tb⟩ := ex
      exact ⟨t,Or.inl tb⟩
    exact ⟨i,Or.inr ⟨ex,rfl⟩⟩
  case unique =>
    rintro b _ a c (ab | ⟨no,rfl⟩) (cb | ⟨none,rfl⟩)
    · exact mono.2 _ _ _ ab cb
    · exact (none ⟨a,ab⟩).elim
    · exact (no ⟨c,cb⟩).elim
    · rfl
  case bound =>
    rintro a b _ (ba | ⟨_,rfl⟩)
    · exact mono.1.input_mem_of_pairMember ba
    · exact hi
  exact ⟨r,fr,fun a b ab => (read _ _).mpr ⟨mono.1.output_mem_of_pairMember ab,Or.inl ab⟩⟩

include hw py split in
theoremₛ omitted_side (comp : Composite_d M g h m) (both : BitSplit_d pairs w m n)
    (cl : Clopen_d M w P U) (ne : ∃ x, M.mem x U) (free : FreeOff_d M w P g U)
    (pre : BitPull_d M w P h U Y) :
    ∃ X, Clopen_d M w P X ∧ (∃ v, M.mem v X) ∧ BitPull_d M w P n X Y := by
  obtain_dep ⟨t,ht⟩ := ne
  have tw := (py _).mp (cl.1 _ ht)
  obtain_dep ⟨s,sw,st,_⟩ := merge_bits Z split tw tw
  have sp := (py _).mpr sw
  have sy := (bit_hit Z split.1.1 pre sp st).mpr ht
  obtain_dep ⟨i,hi,_⟩ := cl.2
  obtain_dep ⟨r,fr,rev⟩ := bit_retraction Z both.2.1 hi
  obtain_dep ⟨X,pull⟩ := bit_pull Z w P r Y
  have cy := bit_clopen Z hw py split.1.1 pre cl
  have transfer a b u (ay : M.mem a Y) (bp : M.mem b P)
      (au : BitRead_d M w n a u) (bu : BitRead_d M w n b u) : M.mem b Y := by
    obtain_dep ⟨_,x,hx,ax⟩ := (pre _).mp ay
    obtain_dep ⟨y,by'⟩ := bit_read Z split.1.1 b
    refine (pre b).mpr ⟨bp,y,free _ hx _ ((py _).mpr by'.1) ?_,by'⟩
    intro j hj no
    obtain_dep ⟨k,hk,jk⟩ := split.1.1.2.2 j hj
    rcases both.2.2.2 _ hk with ⟨l,lk⟩ | ⟨l,lk⟩
    · obtain_dep ⟨v,lv,vk⟩ := (comp _ _).mp lk
      exact (no ⟨l,split.1.2 _ _ _ vk jk ▸ lv⟩).elim
    exact (ax.2 _ _ jk).symm.trans ((au.2 _ _ lk).trans
      ((bu.2 _ _ lk).symm.trans (by'.2 _ _ jk)))
  have back a u (au : BitRead_d M w n a u) (ap : M.mem a P) : M.mem a Y ↔ M.mem u X := by
    obtain_dep ⟨b,ub⟩ := bit_read Z fr u
    have bu : BitRead_d M w n b u :=
      ⟨au.1,fun i j ij => (ub.2 _ _ (rev _ _ ij)).symm⟩
    have bp := (py _).mpr ub.1
    rw [bit_hit Z fr pull ((py u).mpr au.1) ub]
    exact ⟨fun h => transfer _ _ _ h bp au bu,fun h => transfer _ _ _ h ap bu au⟩
  obtain_dep ⟨u,su⟩ := bit_read Z both.2.1.1 s
  refine ⟨X,bit_clopen Z hw py fr pull cy,⟨u,(back _ _ su sp).mp sy⟩,?_⟩
  intro a
  constructor
  · intro ha
    obtain_dep ⟨v,av⟩ := bit_read Z both.2.1.1 a
    exact ⟨cy.1 _ ha,v,(back _ _ av (cy.1 _ ha)).mp ha,av⟩
  rintro ⟨ap,v,hv,av⟩
  exact (back _ _ av ap).mpr hv

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
