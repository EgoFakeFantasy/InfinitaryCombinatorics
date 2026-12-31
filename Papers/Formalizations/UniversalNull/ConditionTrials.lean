import Formalizations.UniversalNull.GenericRatio
import Formalizations.UniversalNull.SampleObligations

/-! Condition a family of finite trials along a directed base. H can
be the *old* ultrafilter: directedness of its sets suffices here.
Arbitrary new subsets are handled by the new trial filter. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
open Forest
namespace Disintegration
variable {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}
variable {Z₀ M₀ N₀ B₀ T₀ R₀ W₀ W₁ w₀ w₁ β γ δ σ τ : M.Domain}

section
variable (M : Structure.{u})
set_predicate Refines_d / refines_m (H) in M :=
  ⟪(∃ U, U ∈ H) ∧ ∀ U ∈ H, ∀ V ∈ H, ∃ W ∈ H, W ⊆ U ∧ W ⊆ V⟫

set_predicate Available_d / available_m (F G H I) in M :=
  ⟪∀ y ∈ G, ∀ W ∈ H, ∃ D ∈ W, ∃ T ∈ I, slice_sat_l(F,y,D,T)⟫

set_predicate Conditioned_d / conditioned_m (F R G H I V) in M :=
  ⟪∃ a ∈ G, ∀ y ∈ G, entry_sat_l(y,a,R) →
    ∃ W ∈ H, ∀ D ∈ W, ∀ T ∈ I, slice_sat_l(F,y,D,T) → T ∈ V⟫

set_predicate Focus_d / focus_m (F R G K) in M :=
  ⟪∀ a ∈ G, ∃ V ∈ K, ∀ T ∈ V, ∀ j ∈ T, vote_sat_l(F,a,j)⟫
end

variable (alg : Birth.Algebra_d pairs A R o) (pan : Panel_d pairs A R o J F)
    (base : Base_d M A R o G) (refineH : Refines_d M H)
    (space : TrialSpace_d pairs w J I) (has : Available_d M F G H I)

include alg base refineH space has in
theoremₛ condition_trials : ∃ K, Trials_d pairs w J I K ∧
    (∀ V, M.mem V K ↔ M.MemberSubset V I ∧ Conditioned_d M F R G H I V) := by
  obtainₛ K,cut := ⟪V ∈ 𝒫(I) | conditioned_sat_l(F,R,G,H,I,V)⟫
  refine ⟨K,⟨fun D h => (space D).mp h,⟨fun V h => ((cut _).mp h).1,?_,?_,?_⟩,?_⟩,cut⟩
  · obtain ⟨a,ag⟩ := base.2.2.1
    obtain ⟨W,wh⟩ := refineH.1
    exact (cut I).mpr ⟨fun _ h => h,a,ag,fun _ _ _ => ⟨W,wh,fun _ _ _ h _ => h⟩⟩
  · intro U V uk uv vi
    obtain ⟨_,a,ag,all⟩ := (cut _).mp uk
    refine (cut V).mpr ⟨vi,a,ag,?_⟩
    intro y yg ya
    obtain ⟨W,wh,h⟩ := all y yg ya
    exact ⟨W,wh,fun D hd T ht s => uv _ (h D hd T ht s)⟩
  · intro U V uk vk
    obtain ⟨ui,a,ag,left⟩ := (cut _).mp uk
    obtain ⟨vi,b,bg,right⟩ := (cut _).mp vk
    obtain ⟨c,cg,ca,cb⟩ := base.2.2.2 _ ag _ bg
    obtainₛ X,meet := ⟪T ∈ U | T ∈ V⟫
    refine ⟨X,(cut _).mpr ⟨fun T h => ui _ ((meet T).mp h).1,c,cg,?_⟩,
      fun T h => ((meet T).mp h).1,fun T h => ((meet T).mp h).2⟩
    intro y yg yc
    have down t (tg : M.mem t G) := alg.2.1 _ (base.1 _ yg) _ (base.1 _ cg) _ (base.1 _ tg) yc
    obtain ⟨Y,yh,l⟩ := left y yg (down a ag ca)
    obtain ⟨P,ph,r⟩ := right y yg (down b bg cb)
    obtain ⟨W,wh,wy,wp⟩ := refineH.2 Y yh P ph
    exact ⟨W,wh,fun D hd T ht s =>
      (meet T).mpr ⟨l D (wy _ hd) T ht s,r D (wp _ hd) T ht s⟩⟩
  intro V vk
  obtain ⟨_,a,ag,get⟩ := (cut _).mp vk
  obtain ⟨W,wh,h⟩ := get _ ag (alg.1 _ (base.1 _ ag))
  obtain ⟨D,dw,T,ht,s⟩ := has _ ag _ wh
  exact ⟨T,h _ dw _ ht s⟩

include pan base refineH in
theoremₛ conditioned_focus (cut : ∀ V, M.mem V K ↔ M.MemberSubset V I ∧ Conditioned_d M F R G H I V) :
    Focus_d M F R G K := by
  intro a ag
  obtainₛ V,rule := ⟪T ∈ I | ∀ j ∈ T, vote_sat_l(F,a,j)⟫
  obtain ⟨W,wh⟩ := refineH.1
  refine ⟨V,(cut _).mpr ⟨fun T h => ((rule T).mp h).1,a,ag,?_⟩,
    fun T h => ((rule T).mp h).2⟩
  intro y yg ya
  refine ⟨W,wh,?_⟩
  intro D _ T ht sy
  refine (rule _).mpr ⟨ht,?_⟩
  intro j jt
  obtain ⟨_,U,ju,yu⟩ := (sy j).mp jt
  obtain ⟨_,_,_,st⟩ := pan
  exact ⟨U,ju,(st _ _ ju).2.1 y yu a (base.1 _ ag) ya⟩

include Z in
theoremₛ conditioned_freq (cut : ∀ V, M.mem V K ↔ M.MemberSubset V I ∧ Conditioned_d M F R G H I V)
    (ag : M.mem a G) (low : ∀ y, M.mem y G → ent y a R → Often_d pairs H F n x y) :
    Frequent_d pairs K F n x := by
  obtainₛ V,rule := ⟪T ∈ I | enough_sat_l(F,n,x,T)⟫ using pairs
  refine ⟨V,(cut _).mpr ⟨fun T h => ((rule T).mp h).1,a,ag,?_⟩,
    fun T h => ((rule T).mp h).2⟩
  intro y yg ya
  obtain ⟨W,wh,l⟩ := low y yg ya
  exact ⟨W,wh,fun D hd T ht s => (rule T).mpr ⟨ht,l D hd T s⟩⟩

end Disintegration
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
