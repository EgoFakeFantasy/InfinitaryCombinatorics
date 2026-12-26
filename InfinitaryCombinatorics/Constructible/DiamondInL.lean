import InfinitaryCombinatorics.Constructible.DiamondGraph
import InfinitaryCombinatorics.Constructible.MorassInL
import DiamondExistence

/-! # Native reading of the universal diamond theorem in L

An ordinal regular in L need not be a cardinal outside L. The native
form therefore quantifies over ordinals and uses constructible clubs,
targets and graphs. A separate corollary treats the full universe.
-/

noncomputable section
namespace InfinitaryCombinatorics.Constructible
open Set Cardinal Ordinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel YesMetaZFC.SetTheory.Ideal
open YesMetaZFC.SetTheory.Definitional.Project
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Jensen.Square
universe u v

namespace Universe
variable {θ : Ordinal.{u}} {κ : Cardinal.{u}}

def SubsetInL (S : Set θ.ToType) : Prop := L_d (M := V) (subset S)

def StationaryInL (S : Set θ.ToType) : Prop :=
  SubsetInL S ∧ StationaryRelative SubsetInL S

def DiamondInL (S : Set θ.ToType) : Prop :=
  SubsetInL S ∧ DiamondRelative SubsetInL (fun d => L_d (M := V) (guessSequence d)) S

theorem subsets_in_L : (inner.HasSubset (θ := θ)) = SubsetInL :=
  funext fun s => propext (inner_subset_iff s)

theorem stationary_in_L_iff [NoMaxOrder θ.ToType] {A : L.{u}.Domain}
    (a : L.MemberSubset A (inner.val θ)) :
    Oc_stationary_d (inner.val θ) A ↔ StationaryInL (inner.row θ A) := by
  have m : SubsetInL (inner.row θ A) := (inner_subset_iff _).mp ⟨A,a,rfl⟩
  rw [inner.stationary_iff a,subsets_in_L,StationaryInL,and_iff_right m]

theorem diamond_in_L_iff [NoMaxOrder θ.ToType] {A : L.{u}.Domain}
    (a : L.MemberSubset A (inner.val θ)) :
    Diamond.Exists_d (inner.val θ) A ↔ DiamondInL (inner.row θ A) := by
  have m : SubsetInL (inner.row θ A) := (inner_subset_iff _).mp ⟨A,a,rfl⟩
  have g : (inner.HasGraph (θ := θ)) = (fun d => L_d (M := V) (guessSequence d)) :=
    funext fun d => propext (inner_guess_iff d)
  rw [inner.diamond_iff,subsets_in_L,g,DiamondInL,and_iff_right m]

theorem diamond_statement_in_L_iff :
    V.{u}.SatisfiesSentence (Thinning.inL Diamond.statement) ↔
      ∀ θ : Ordinal.{u}, RegularInL θ → ∀ S : Set θ.ToType, StationaryInL S → DiamondInL S := by
  rw [relativized_iff,Diamond.statement_iff innerZF]
  constructor
  · intro h α reg S stat
    let _inst := inner.noMax reg.base.lim
    obtain ⟨A,a,rfl⟩ := (inner_subset_iff S).mpr stat.1
    exact (diamond_in_L_iff a).mp (h _ _ _ inner.omega ⟨reg.2.isCardinal,inner.into reg.1⟩
      reg.2 ((stationary_in_L_iff a).mpr stat))
  intro h w k A hw hk reg stat
  obtain rfl := hw.eq_l innerZF.1 inner.omega
  obtain ⟨α,rfl⟩ := inner_ordinals reg.isCardinal.1
  have r : RegularInL α := ⟨inner.lt.mp hk.2,reg⟩
  let _inst := inner.noMax r.base.lim
  exact (diamond_in_L_iff stat.1).mpr (h α r _ ((stationary_in_L_iff stat.1).mp stat))

theorem diamond_in_L (reg : RegularInL θ) {S : Set θ.ToType}
    (stat : StationaryInL S) : DiamondInL S :=
  diamond_statement_in_L_iff.mp (FirstOrderSemantics.sound_l zf Diamond.statement_in_L_derives)
    θ reg S stat

/-- The internal theorem also applies at each ambient uncountable regular cardinal. -/
theorem diamond_at_cardinal (unc : ℵ₀ < κ) (reg : κ.IsRegular)
    {S : Set κ.ord.ToType} (stat : StationaryInL S) : DiamondInL S :=
  diamond_in_L (.of_cardinal unc reg) stat

/-- Full visibility of targets and clubs suffices for ordinary diamond. -/
theorem diamond_of_subsets_in_L (reg : RegularInL θ)
    (all : ∀ A : Set θ.ToType, SubsetInL A) {S : Set θ.ToType} (stat : Stationary S) :
    DiamondOn S := by
  obtain ⟨d,_,h⟩ := (diamond_in_L reg ⟨all S,stat.relative SubsetInL⟩).2
  exact h.diamond all

/-- The unrestricted native predicate follows under V = L in the full graph model. -/
theorem diamond_of_V_eq_L (vl : V.{u}.SatisfiesSentence Axioms.vl_axiom)
    (unc : ℵ₀ < κ) (reg : κ.IsRegular) {S : Set κ.ord.ToType} (stat : Stationary S) :
    DiamondOn S := by
  let f := fun _ : FreeVarId => ordinals.val κ.ord
  have all := (vl_sat_l (ZF.modelsKP zf) f).mp
    ((Structure.satisfiesSentence_iff _ _).mp vl f)
  exact diamond_of_subsets_in_L (.of_cardinal unc reg) (fun _ => all _) stat

end Universe

end InfinitaryCombinatorics.Constructible
