import Formalizations.UniversalNull.CoreMap

/-! Direct interpretation of old closed pieces is contained in the iterated interpretation. The old set of points need not itself be closed in the middle model. -/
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
open Forest Insertion YesMetaZFC.SetTheory.InnerModel
variable {N₁ : Structure.{u}} (Z' : N₁.Models ZFC) (ι : M.Domain → N₁.Domain)
    (inj : Function.Injective ι) (full : ∀ q v, N₁.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "target" => kpair_interpretation_l N₁ Z'.1 (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l Z')))
local_alias "edge" => image_entry_iff_l ι inj full (KP.exists_pair kp) Z'.1
local_alias "im" => image_member_l ι inj full
open Samples Samples.Mesh Samples.Pricing Samples.Average Birth
open RandomInput

include Z in
theoremₛ closure_in_cores (book : ClosedBook_d M w P K) (cx : Cores_d M w P I X Y)
    (ht : M.mem T I) (tp : M.MemberSubset T P) (tx : M.MemberSubset T X) :
    ∃ U, M.mem U K ∧ M.MemberSubset T U ∧ M.MemberSubset U Y := by
  obtainₛ U,cut := ⟪x ∈ P | inTree_sat_l(w,T,x)⟫
  have closed : Closed_d M w P U := by
    refine ⟨fun x h => ((cut _).mp h).1,?_⟩
    intro x hx no
    apply Classical.byContradiction
    intro fail
    apply no
    refine (cut _).mpr ⟨hx,?_⟩
    intro n hn
    apply Classical.byContradiction
    intro miss
    apply fail
    refine ⟨n,hn,?_⟩
    intro y _ xy yu
    obtain ⟨a,ta,ya⟩ := ((cut _).mp yu).2 _ hn
    exact miss ⟨a,ta,link xy ya⟩
  exact ⟨U,(book _).mpr closed,fun a ta => (cut _).mpr
    ⟨tp _ ta,fun _ _ => ⟨a,ta,fun _ _ => Iff.rfl⟩⟩,fun a ua => (cx _).mpr
      ⟨closed.1 _ ua,T,ht,tx,((cut _).mp ua).2⟩⟩

include Z Z' inj full in
theoremₛ iterated_cores {P' X' Y' : N₁.Domain}
    (book : ClosedBook_d M w P K) (cx : Cores_d M w P I X Y)
    (ok : ∀ T, M.mem T I → M.MemberSubset T P)
    (direct : Cores_d N₁ (ι w) P' (ι I) (ι X) X')
    (via : Cores_d N₁ (ι w) P' (ι K) (ι Y) Y') : N₁.MemberSubset X' Y' := by
  intro x hx
  obtain_dep ⟨xp,T,ht,tx,tr⟩ := (direct _).mp hx
  obtain_dep ⟨T,h,rfl⟩ := (full _ _).mp ht
  obtain_dep ⟨U,hu,tu,uy⟩ := closure_in_cores Z book cx h (ok _ h) ((image_subset_iff_l ι inj full).mp tx)
  refine (via _).mpr ⟨xp,ι U,(im).mpr hu,(image_subset_iff_l ι inj full).mpr uy,?_⟩
  intro n hn
  obtain ⟨a,ta,xa⟩ := tr _ hn
  exact ⟨a,(image_subset_iff_l ι inj full).mpr tu _ ta,xa⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
