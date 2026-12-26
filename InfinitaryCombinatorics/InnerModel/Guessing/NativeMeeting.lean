import InfinitaryCombinatorics.InnerModel.Guessing.Meeting
import InfinitaryCombinatorics.InnerModel.Guessing.NativeCountable
import InfinitaryCombinatorics.InnerModel.SmallPowers
import InfinitaryCombinatorics.Principles.ShelahGuessing.Lists

/-! # Reading arbitrary internal meeting families in the full graph universe -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open ShelahGuessing
variable {θ κ : Cardinal.{u}} {α : Ordinal.{u}}

theorem subset_size_iff (A : Set α.ToType) (θ : Cardinal.{u}) :
    V.Equinumerous (pairs zf) (subset A) (ordinals.val θ.ord) ↔ #A = θ := by
  rw [(setPresentation A).equinumerous_iff (Presents.ordinal _),mk_ord_toType]

theorem subset_inter_iff (Y X : Set α.ToType) (z : V.{u}.Domain) :
    V.mem z (subset (Y ∩ X)) ↔ V.mem z (subset Y) ∧ V.mem z (subset X) := by
  rw [mem_subset,mem_subset,mem_subset]
  constructor
  · rintro ⟨i,⟨hi,hj⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,⟨i,hj,rfl⟩⟩
  rintro ⟨⟨i,hi,rfl⟩,⟨j,hj,h⟩⟩
  obtain rfl := ordinals.point_inj h
  exact ⟨i,⟨hi,hj⟩,rfl⟩

theorem hit_iff (Y X : Set α.ToType) :
    Hit (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (subset Y) (subset X) ↔
      #(Y ∩ X : Set α.ToType) = ℵ₀ := by
  rw [← subset_size_iff]
  constructor
  · rintro ⟨U,hu,he⟩
    have eq : U = subset (Y ∩ X) :=
      zf.1.eq_of_same_members _ _ fun z => (hu z).trans (subset_inter_iff Y X z).symm
    exact eq ▸ he
  exact fun h => ⟨_,subset_inter_iff Y X,h⟩

/-- The same concrete family of subsets works on both sides. -/
theorem meetingFamily_iff (P : Set (Set (Point κ))) :
    MeetingFamily (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val θ.ord)
      (ordinals.val κ.ord) (family P) ↔
    #P ≤ κ ∧ (∀ Y ∈ P, #Y = ℵ₀) ∧
      ∀ X : Set (Point κ), #X = θ → ∃ Y ∈ P, #(Y ∩ X : Set (Point κ)) = ℵ₀ := by
  constructor
  · rintro ⟨size,small,meet⟩
    refine ⟨((familyPresentation P).bound_iff κ).mp size,?_,?_⟩
    · intro Y hy
      exact (subset_size_iff Y _).mp (small _ ((mem_family P _).mpr ⟨Y,hy,rfl⟩)).2
    intro X hx
    obtain ⟨y,m,h⟩ := meet _ (inOrdinal X) ((subset_size_iff X _).mpr hx)
    obtain ⟨Y,hy,rfl⟩ := (mem_family P y).mp m
    exact ⟨Y,hy,(hit_iff Y X).mp h⟩
  rintro ⟨size,small,meet⟩
  refine ⟨((familyPresentation P).bound_iff κ).mpr size,?_,?_⟩
  · intro y m
    obtain ⟨Y,hy,rfl⟩ := (mem_family P y).mp m
    exact ⟨inOrdinal Y,(subset_size_iff Y _).mpr (small _ hy)⟩
  intro x sub hx
  let X := ordinals.row κ.ord x
  have e : subset X = x := subset_row sub
  have hX := (subset_size_iff X θ).mp (by rw [e]; exact hx)
  obtain ⟨Y,m,h⟩ := meet X hX
  exact ⟨subset Y,(mem_family P _).mpr ⟨Y,m,rfl⟩,by rw [← e]; exact (hit_iff Y X).mpr h⟩

theorem hasMeeting_iff :
    HasMeeting (pairs zf) (ordinals.val (ℵ₀ : Cardinal.{u}).ord) (ordinals.val θ.ord)
      (ordinals.val κ.ord) ↔ H θ κ := by
  constructor
  · rintro ⟨Q,hq⟩
    have e := family_read (θ := κ.ord) (F := Q) (fun x m => (hq.2.1 x m).1)
    rw [← e] at hq
    exact ⟨_,(meetingFamily_iff _).mp hq⟩
  rintro ⟨P,hp⟩
  exact ⟨_,(meetingFamily_iff P).mpr hp⟩

theorem meeting_native_iff :
    V.{u}.SatisfiesSentence meeting ↔ ∀ κ : Cardinal.{u}, ℵ₁ ≤ κ → H ℵ₁ κ := by
  rw [meeting_iff zf]
  have wo : V.{u}.IsOmega (ordinals.val (ℵ₀ : Cardinal.{u}).ord) := by rw [ord_aleph0]; exact ordinals.omega
  have next := hartogs (ℵ₀ : Cardinal.{u})
  rw [succ_aleph0] at next
  constructor
  · intro h κ hk
    apply hasMeeting_iff.mp
    exact h _ _ _ wo next (by rw [ord_aleph0]; exact nativeUncountable (aleph_one_le_iff.mp hk))
  intro h w t a hw ht ca
  obtain rfl := hw.eq_l zf.1 wo
  obtain ⟨κ,rfl⟩ := initial ca.1
  rw [unique_hartogs ht next]
  exact hasMeeting_iff.mpr (h κ (aleph_one_le_iff.mpr (ord_lt_ord.mp (ordinals.lt.mp ca.2))))

theorem meeting_of_no_inner_measurable (no : ¬ HasInnerMeasurable.{u})
    (hk : ℵ₁ ≤ κ) : H ℵ₁ κ :=
  meeting_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels no) meeting_derives) κ hk

theorem local_pr_of_no_inner_measurable (no : ¬ HasInnerMeasurable.{u})
    (hk : ℵ₁ ≤ κ) (hl : CoherentLists κ) : Pr (Order.succ κ) ℵ₁ :=
  hl.pr hk (meeting_of_no_inner_measurable no hk)

end InfinitaryCombinatorics.DoddJensen.Guessing
