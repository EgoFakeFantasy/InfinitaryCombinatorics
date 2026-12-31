import Formalizations.UniversalNull.OpenTestRead
import Formalizations.UniversalNull.TraceReached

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

include inj all in
theoremₛ enters_iff :
    Enters_d N₀ (ι w) (ι U) (ι x) ↔ Enters_d M w U x := by
  constructor
  · rintro ⟨b,hb,tree⟩
    obtain_dep ⟨a,ha,rfl⟩ := (all U b).mp hb
    exact ⟨a,ha,(image_tree ι inj all).mp tree⟩
  rintro ⟨b,hb,tree⟩
  exact ⟨ι b,(mem).mpr hb,(image_tree ι inj all).mpr tree⟩

include Z' inj all hw py in
theoremₛ test_code_iff (sub : ∀ b, M.mem b T → M.MemberSubset b P) :
    TestCode_d tar (ι w) (ι T) (ι i) (ι U) ↔ TestCode_d pairs w T i U := by
  constructor
  · rintro ⟨le,⟨b,hb⟩,cheap,dir⟩
    obtain_dep ⟨a,ha,rfl⟩ := (all U _).mp hb
    have ut : M.MemberSubset U T := (subset_iff ι inj all).mp le
    refine ⟨ut,⟨a,ha⟩,?_,?_⟩
    · intro c hc
      exact (cheap_iff Z hw py Z' ι inj all (sub c (ut _ hc)) (fun _ _ => mem)).mp
        (cheap _ ((mem).mpr hc))
    intro x hx y hy
    obtain_dep ⟨d,hd,xd,yd⟩ := dir (ι x) ((mem).mpr hx) (ι y) ((mem).mpr hy)
    obtain_dep ⟨v,hv,rfl⟩ := (all U _).mp hd
    exact ⟨v,hv,(subset_iff ι inj all).mp xd,(subset_iff ι inj all).mp yd⟩
  rintro ⟨ut,⟨b,hb⟩,cheap,dir⟩
  refine ⟨(subset_iff ι inj all).mpr ut,⟨ι b,(mem).mpr hb⟩,?_,?_⟩
  · intro x hx
    obtain_dep ⟨a,ha,rfl⟩ := (all U _).mp hx
    exact (cheap_iff Z hw py Z' ι inj all (sub _ (ut _ ha)) (fun _ _ => mem)).mpr (cheap _ ha)
  intro x hx y hy
  obtain_dep ⟨a,ha,rfl⟩ := (all U _).mp hx
  obtain_dep ⟨c,hc,rfl⟩ := (all U _).mp hy
  obtain_dep ⟨d,hd,ad,cd⟩ := dir _ ha _ hc
  exact ⟨ι d,(mem).mpr hd,(subset_iff ι inj all).mpr ad,(subset_iff ι inj all).mpr cd⟩

variable (bk : Book_d M w P T) (py' : N₀.IsPowerSetOf P' (ι w))
include Z Z' inj all hw py bk py'

theoremₛ encode_new_test (hi : M.mem i w) (hr : M.mem r w) (sr : M.SuccessorOf r i)
    (op : Open_d N₀ (ι w) P' X') (small : Light_d tar (ι w) P' (ι r) X') :
    ∃ U, TestCode_d tar (ι w) (ι T) (ι i) U ∧ ∀ x, N₀.mem x X' → Enters_d N₀ (ι w) U x := by
  have law := checked_law Z Z' ι inj all hw py
  exact encode_test Z' law.1 (law.2 P' py').1 (fun _ cl cost =>
    cheap_trace Z hw py Z' ι inj all bk py' ((mem).mpr hi) cl cost)
      ((mem).mpr hr) ((image_successor_iff_l kp Z'.1 ι inj all).mp sr) op small

theoremₛ read_new_test (sr : M.SuccessorOf r i)
    {U' : N₀.Domain} (code : TestCode_d tar (ι w) (ι T) (ι i) U') :
    ∃ O, Open_d N₀ (ι w) P' O ∧ Light_d tar (ι w) P' (ι r) O ∧
      ∀ x, N₀.mem x O ↔ N₀.mem x P' ∧ Enters_d N₀ (ι w) U' x := by
  have law := checked_law Z Z' ι inj all hw py
  apply read_test Z' law.1 py' code ((image_successor_iff_l kp Z'.1 ι inj all).mp sr)
  intro b hb X ex
  obtain_dep ⟨d,hd,rfl⟩ := (all T _).mp (code.1 b hb)
  have cost := (cheap_iff Z hw py Z' ι inj all ((bk _).mp hd).1 (fun _ _ => mem)).mp
    (code.2.2.1 _ hb)
  exact cheap_expand Z hw py Z' ι inj all bk py' hd cost ex

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
