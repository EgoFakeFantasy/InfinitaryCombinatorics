import Formalizations.UniversalNull.KeyShift
import Formalizations.UniversalNull.SliceTrace

/-! The designated unary key on each tape really defines a nonempty clopen slice. Simultaneous decoding is exact on the slice. -/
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
variable (small : fin Ω) (subΩ : M.MemberSubset Ω w) (idx : TapeIndex_d M w Ω Ω₀)
local_alias "bit" => fun c i j => Bit_d M Ω₀ c i w j
local_alias "sum" => M.IsOrdinalAddition pairs
variable (shift : KeyShift_d pairs w Ω Ω₀ g)

variable (M : Structure.{u}) in
set_predicate KeyCylinder_d / keyCylinder_m (w P Ω Ω₀ U) in M :=
  ⟪∀ x, x ∈ U ↔ x ∈ P ∧ ∀ c ∈ Ω, ∀ i ∈ w, (i ∈ c ∨ Formula.satisfies_extensionalEq_iff_eq(i,c)) →
    ∀ j, Prefix.bit_sat_l(Ω₀,c,i,w,j) → (j ∈ x ↔ i ∈ c)⟫

include Z in
theoremₛ key_cylinder (w P Ω Ω₀ : M.Domain) :
    ∃ U, KeyCylinder_d M w P Ω Ω₀ U := by
  obtainₛ U,read := ⟪x ∈ P | ∀ c ∈ Ω, ∀ i ∈ w, (i ∈ c ∨ i = c) →
    ∀ j, Prefix.bit_sat_l(Ω₀,c,i,w,j) → (j ∈ x ↔ i ∈ c)⟫
  exact ⟨U,read⟩

include hw subΩ idx shift in
theoremₛ omitted_key (hc : M.mem c Ω) (hi : M.mem i w) (ij : bit c i j) :
    (¬ ∃ a, ent a j g) ↔ M.mem i c ∨ i = c := by
  obtain_dep ⟨n,sn,hn⟩ := hw.1.2 _ (subΩ _ hc)
  exact (omitted_iff Z hw subΩ idx shift hc hn sn hi ij).trans
    ((sn i).trans (or_congr Iff.rfl
      ⟨Z.1.eq_of_same_members _ _,fun e => e ▸ fun _ => Iff.rfl⟩))

variable (box : KeyCylinder_d M w P Ω Ω₀ U)
include hw py small subΩ idx shift box in
theoremₛ key_slice : BitSlice_d M w P g U := by
  have wo := hw.isOrdinal kp
  refine ⟨⟨fun _ h => ((box _).mp h).1,?_⟩,?_,?_,?_⟩
  · obtain_dep ⟨m,hm,bound⟩ := ZF.finite_nat_bound_l pairs zf hw small subΩ
    obtain_dep ⟨l,hl,all⟩ := tracks_bound Z hw small idx hm
    refine ⟨l,hl,?_⟩
    intro x hx y hy ag
    refine (box _).mpr ⟨hy,?_⟩
    intro c hc i hi pre j ij
    have im : M.mem i m := pre.elim (fun h => (wo.mem hm).transitive _ (bound _ hc) _ h)
      (fun e => e.symm ▸ bound _ hc)
    exact (ag _ (all _ hc _ im _ ij)).symm.trans (((box _).mp hx).2 _ hc _ hi pre _ ij)
  · obtainₛ x,read := ⟪j ∈ w | ∃ c ∈ Ω, ∃ i ∈ c, Prefix.bit_sat_l(Ω₀,c,i,w,j)⟫
    refine ⟨x,(box _).mpr ⟨(py _).mpr (fun _ h => ((read _).mp h).1),?_⟩⟩
    intro c hc i hi _ j ij
    obtain_dep ⟨k,hk,ik⟩ := idx.1 _ hc _ hi
    refine ⟨?_,fun e => (read _).mpr ⟨idx.2.1 _ _ _ _ ik ij ▸ hk,c,hc,i,e,ij⟩⟩
    intro h
    obtain_dep ⟨_,d,_,a,ad,aj⟩ := (read _).mp h
    obtain ⟨rfl,rfl⟩ := idx.2.2.1 _ _ _ _ _ aj ij
    exact ad
  · intro x hx y hy same
    refine (box _).mpr ⟨hy,?_⟩
    intro c hc i hi pre j ij
    obtain_dep ⟨k,hk,ik⟩ := idx.1 _ hc _ hi
    have hj : M.mem j w := idx.2.1 _ _ _ _ ik ij ▸ hk
    exact (same _ hj ((omitted_key Z hw subΩ idx shift hc hi ij).mpr pre)).symm.trans
      (((box _).mp hx).2 _ hc _ hi pre _ ij)
  intro x hx y hy j hj no
  obtain_dep ⟨c,hc,i,hi,ij⟩ := idx.2.2.2 _ hj
  have pre := (omitted_key Z hw subΩ idx shift hc hi ij).mp no
  exact (((box _).mp hx).2 _ hc _ hi pre _ ij).trans
    (((box _).mp hy).2 _ hc _ hi pre _ ij).symm

include hw subΩ idx shift box in
theoremₛ strip_tape (hx : M.mem x U) (xy : BitRead_d M w g x y)
    (hc : M.mem c Ω) (xa : Tape_d M w Ω₀ c w x a) (yb : Tape_d M w Ω₀ c w y b) :
    Unary_d pairs w c b a := by
  obtain_dep ⟨n,sn,hn⟩ := hw.1.2 _ (subΩ _ hc)
  refine ⟨n,hn,sn,?_,?_⟩
  · intro i hin
    have hi := (hw.isOrdinal kp).transitive _ hn _ hin
    obtain_dep ⟨j,hj,ij⟩ := idx.1 _ hc _ hi
    have pre := (omitted_key Z hw subΩ idx shift hc hi ij).mp
      ((omitted_iff Z hw subΩ idx shift hc hn sn hi ij).mpr hin)
    exact (((box _).mp hx).2 _ hc _ hi pre _ ij).symm.trans (xa _ hi _ ij)
  intro i hi j add
  have hj := ZF.ordinalAddition_mem_omega zf pairs hw hn hi add
  obtain_dep ⟨p,_,ip⟩ := idx.1 _ hc _ hi
  obtain_dep ⟨q,_,jq⟩ := idx.1 _ hc _ hj
  have pq := shift.2 _ hc _ hi _ ip _ hn sn _ add _ jq
  exact (xa _ hj _ jq).symm.trans ((xy.2 _ _ pq).trans (yb _ hi _ ip))

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
