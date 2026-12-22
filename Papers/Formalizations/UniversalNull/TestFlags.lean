import Formalizations.UniversalNull.TestTransport
import Formalizations.UniversalNull.PreparationReading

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
open RandomInput
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
  (inj : Function.Injective ι) (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
variable {P' X' : N₀.Domain}
local_alias "mem" => image_member_l ι inj all
local_alias "tar" => pairing Z'

def Flag (M : Structure.{u}) (W : M.Domain) (Γ : M.Domain → Prop) (b : M.Domain) :=
  ∃ p, Γ p ∧ Entry_d M b p W

/-- The accepted letters need not form a ground set. All existential
witnesses in this assertion are individual old letters or conditions. -/
def Flags (J₀ : kpair_convention_l.Interpretation M) (w T i W : M.Domain)
    (Γ : M.Domain → Prop) : Prop :=
  (∃ b, M.mem b T ∧ Flag M W Γ b) ∧
  (∀ b, M.mem b T → Flag M W Γ b → Cheap_d J₀ w i b) ∧
  ∀ b, M.mem b T → Flag M W Γ b → ∀ c, M.mem c T → Flag M W Γ c →
    ∃ d, M.mem d T ∧ Flag M W Γ d ∧ M.MemberSubset b d ∧ M.MemberSubset c d

variable (bk : Book_d M w P T) {Γ : M.Domain → Prop}
variable (rows : ∀ b, M.mem b T → (N₀.mem (ι b) X' ↔ Flag M W Γ b))
include Z' inj all hw py bk rows in
theoremₛ flags_iff (sub : N₀.MemberSubset X' (ι T)) :
    TestCode_d tar (ι w) (ι T) (ι i) X' ↔ Flags pairs w T i W Γ := by
  have pay b (hb : M.mem b T) : Cheap_d tar (ι w) (ι i) (ι b) ↔ Cheap_d pairs w i b :=
    cheap_iff Z hw py Z' ι inj all ((bk _).mp hb).1 (fun _ _ => mem)
  constructor
  · rintro ⟨_,⟨x,hx⟩,cost,dir⟩
    obtain_dep ⟨a,ha,rfl⟩ := (all T _).mp (sub x hx)
    refine ⟨⟨a,ha,(rows _ ha).mp hx⟩,fun b hb yes =>
      (pay _ hb).mp (cost _ ((rows _ hb).mpr yes)),?_⟩
    intro b hb yes c hc ok
    obtain_dep ⟨y,hy,by',cy⟩ := dir _ ((rows _ hb).mpr yes) _ ((rows _ hc).mpr ok)
    obtain_dep ⟨d,hd,rfl⟩ := (all _ _).mp (sub y hy)
    exact ⟨d,hd,(rows _ hd).mp hy,(subset_iff ι inj all).mp by',(subset_iff ι inj all).mp cy⟩
  rintro ⟨⟨a,ha,yes⟩,cost,dir⟩
  refine ⟨sub,⟨ι a,(rows _ ha).mpr yes⟩,?_,?_⟩
  · intro x hx
    obtain_dep ⟨b,hb,rfl⟩ := (all T _).mp (sub _ hx)
    exact (pay _ hb).mpr (cost _ hb ((rows _ hb).mp hx))
  intro x hx y hy
  obtain_dep ⟨b,hb,rfl⟩ := (all T _).mp (sub _ hx)
  obtain_dep ⟨c,hc,rfl⟩ := (all T _).mp (sub _ hy)
  obtain_dep ⟨d,hd,ok,bd,cd⟩ := dir b hb ((rows _ hb).mp hx) c hc ((rows _ hc).mp hy)
  exact ⟨ι d,(rows _ hd).mpr ok,(subset_iff ι inj all).mpr bd,(subset_iff ι inj all).mpr cd⟩

include all rows in
theoremₛ entered_iff (sub : N₀.MemberSubset X' (ι T)) {y : N₀.Domain} :
    Enters_d N₀ (ι w) X' y ↔ ∃ b, M.mem b T ∧ Flag M W Γ b ∧ InTree_d N₀ (ι w) (ι b) y := by
  constructor
  · rintro ⟨x,hx,tree⟩
    obtain_dep ⟨b,hb,rfl⟩ := (all T _).mp (sub _ hx)
    exact ⟨b,hb,(rows _ hb).mp hx,tree⟩
  rintro ⟨b,hb,yes,tree⟩
  exact ⟨ι b,(rows _ hb).mpr yes,tree⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
