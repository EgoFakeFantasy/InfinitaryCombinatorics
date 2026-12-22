import Formalizations.UniversalNull.BitWindow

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
open Forest RandomInput
variable {Γ₀ : M.Domain → Prop} (src : Cond_order_d M e V e) (g₀ : Generic_d M e V e Γ₀)
local_alias "Start" => extension_l M zf e V e Γ₀
variable (gb : Γ₀ b) (ι : M.Domain → (Start).Domain)
    (chk : ∀ x a, Check_d M b x a → Qval_d M e V e Γ₀ a (ι x))
    (full : ∀ x y, (Start).mem y (ι x) ↔ ∃ r, M.mem r x ∧ ι r = y)
    (inj : Function.Injective ι) {L' : (Start).Domain} (vl : Qval_d M e V e Γ₀ t L')
local_alias "zs" => preserves_zfc_l src Z g₀
local_alias "im" => image_member_l ι inj full

include src g₀ gb chk full inj vl in
theoremₛ graph_window (uni : RandomInput.Uniform_d (Start) (ι w) L')
    {N : Structure.{u}} (zn : N.Models ZFC) (σ : (Start).Domain → N.Domain)
    (one : Function.Injective σ) (all : ∀ x y, N.mem y (σ x) ↔ ∃ q, (Start).mem q x ∧ σ q = y)
    {x' y' : N.Domain} (point : GraphClosure_d N (σ (ι w)) (σ L') x' y')
    (hw : M.IsOmega w) (hn : M.mem n w) :
    ∃ m, M.mem m w ∧ ∀ a, Agree_d N (σ (ι m)) (σ (ι a)) x' →
      ∃ p v, Γ₀ p ∧ BitWindow_d M e V b t m a n v p ∧
        (N.mem (σ (ι n)) y' ↔ M.mem n v) := by
  obtain_dep ⟨l,sl,hl⟩ := hw.1.2 n hn
  have nl : M.mem n l := (sl n).mpr (.inr fun _ => Iff.rfl)
  obtain_dep ⟨r,hr,mod⟩ := uni _ ((im).mpr hl)
  obtain_dep ⟨m,hm,rfl⟩ := (full _ _).mp hr
  have mem {x y} : N.mem (σ x) (σ y) ↔ (Start).mem x y := image_member_l σ one all
  obtain_dep ⟨u,v,uv,xu,yv⟩ := point _ (mem.mpr hr) _ (mem.mpr ((im).mpr hl))
  obtain_dep ⟨s,z,sz,rfl,rfl⟩ := image_entry_pull_l (ZF.modelsKP (ZFC.models_zf_l zs)) zn.1 σ one all uv
  have value := (yv _ (mem.mpr ((im).mpr nl))).trans mem
  have represent : ∃ c, (Start).mem (ι n) z ↔ M.mem n c := by
    by_cases h : (Start).mem (ι n) z
    · exact ⟨w,iff_of_true h hn⟩
    exact ⟨n,iff_of_false h (KP.mem_irrefl_d kp n)⟩
  obtain_dep ⟨c,bit⟩ := represent
  refine ⟨m,hm,?_⟩
  intro a ax
  have close := (old_agree σ one all).mp (link ax xu)
  have vote : ConstantBit_d (Start) L' (ι m) (ι a) (ι n) (ι c) := by
    intro x y xy ag
    exact (mod x y s z xy sz (link (CantorMass.flip ag) close) _ ((im).mpr nl)).trans
      (bit.trans (im).symm)
  obtain_dep ⟨p,gp,pin⟩ := (bit_window_iff Z src g₀ gb ι chk vl).mpr vote
  exact ⟨p,c,gp,pin,value.trans bit⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
