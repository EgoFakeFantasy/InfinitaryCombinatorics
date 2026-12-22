import Formalizations.UniversalNull.OmittedBits
import Formalizations.UniversalNull.PrefixOpen

/-! Prepending n prescribed bits is the restriction of a track to the cylinder on its omitted coordinates. The length may be nonstandard. -/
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

include hw hn in
theoremₛ offset_bits :
    ∃ g, M.IsSetInjectionFromTo pairs g w w ∧
      ∀ i j, ent i j g ↔ M.mem i w ∧ plus j n i := by
  have wo := hw.isOrdinal kp
  obtainₛ g,fg,read := ⟪i ∈ w ↦ j ∈ w | Formula.satisfies_isOrdinalAddition_iff(j,n,i)⟫ using pairs
  case total =>
    intro i hi
    obtain_dep ⟨j,add,_⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hi)
    exact ⟨j,add⟩
  case unique =>
    intro i hi j k ij ik
    obtain_dep ⟨_,_,uniq⟩ := ZF.ordinalAddition_existsUnique zf pairs n (wo.mem hi)
    exact (uniq j ij).trans (uniq k ik).symm
  case bound =>
    intro i j hi ij
    exact ZF.ordinalAddition_mem_omega zf pairs hw hn hi ij
  refine ⟨g,⟨fg,?_⟩,read⟩
  intro i l j ij lj
  obtain ⟨hi,s⟩ := (read _ _).mp ij
  obtain ⟨hl,t⟩ := (read _ _).mp lj
  exact ZF.ordinalAddition_right_injective zf pairs (wo.mem hn) (wo.mem hi) (wo.mem hl) s t

include hw hn shift in
theoremₛ offset_omits (hj : M.mem j w) : (¬ ∃ i, ent i j g) ↔ M.mem j n := by
  refine ⟨fun free => Classical.byContradiction fun out => ?_,?_⟩
  · obtain_dep ⟨i,hi,add⟩ := Prefix.offset Z hw hn hj out
    exact free ⟨i,(shift _ _).mpr ⟨hi,add⟩⟩
  rintro inside ⟨i,ij⟩
  obtain ⟨hi,add⟩ := (shift _ _).mp ij
  exact Prefix.outside Z hw hn hi add inside

include hw hn ha shift cap in
theoremₛ offset_slice : BitSlice_d M w P g U := by
  refine ⟨clopen_tube hn cap,⟨a,(cap _).mpr ⟨ha,fun _ _ => Iff.rfl⟩⟩,?_,?_⟩
  · intro x hx y hy same
    refine (cap _).mpr ⟨hy,?_⟩
    intro j hj
    have jw := (hw.isOrdinal kp).transitive _ hn _ hj
    exact (((cap _).mp hx).2 j hj).trans (same _ jw ((offset_omits Z hw hn shift jw).mpr hj))
  intro x hx y hy j hj out
  have h := (offset_omits Z hw hn shift hj).mp out
  exact (((cap _).mp hx).2 _ h).symm.trans (((cap _).mp hy).2 _ h)

include py shift cap in
theoremₛ offset_trace (cx : M.MemberSubset X P)
    (image : Prefix.Slice_d pairs w P n a X Y) (pre : BitPull_d M w P g X W) :
    ∀ t, M.mem t U → (M.mem t W ↔ M.mem t Y) := by
  intro t ht
  obtain ⟨hp,agree⟩ := (cap _).mp ht
  rw [pre t, image t]
  constructor
  · rintro ⟨_,x,hx,_,bits⟩
    exact ⟨hp,x,hx,agree,fun i hi j add => bits i j ((shift _ _).mpr ⟨hi,add⟩)⟩
  rintro ⟨_,x,hx,_,bits⟩
  refine ⟨hp,x,hx,(py _).mp (cx _ hx),?_⟩
  intro i j ij
  obtain ⟨hi,add⟩ := (shift _ _).mp ij
  exact bits _ hi _ add

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
