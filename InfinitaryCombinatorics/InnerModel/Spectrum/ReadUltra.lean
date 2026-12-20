import InfinitaryCombinatorics.InnerModel.Spectrum.Labels
import InfinitaryCombinatorics.InnerModel.Products.ReadRepresentation

/-! # Reading the very same ultrafilter and support -/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open Set Cardinal
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
universe u
open PCF PcfProject
open FilterZF
open Products
variable {X : Type u} {A U F : V.{u}.Domain} (e : Presents X A)
  {J : SetIdeal X} {a : X → Cardinal.{u}} {κ τ : Cardinal.{u}}

theorem memberCode (D : Filter X) (S : Set X) :
    V.mem (e.ofSet S) (filterCode e D) ↔ S ∈ D := by
  change S ∈ readFilter e (filterOfCode e D) ↔ S ∈ D
  rw [read_code]

theorem complement (S : Set X) (x : V.{u}.Domain) :
    V.mem x (e.ofSet Sᶜ) ↔ V.mem x A ∧ ¬ V.mem x (e.ofSet S) := by
  constructor
  · intro m
    obtain ⟨i, hi, rfl⟩ := (e.inSet Sᶜ x).mp m
    exact ⟨e.point i, fun h => hi ((e.belongs S i).mp h)⟩
  rintro ⟨m, no⟩
  obtain ⟨i, rfl⟩ := (e.mem x).mp m
  exact (e.belongs Sᶜ i).mpr (fun h => no ((e.belongs S i).mpr h))

theorem ultra_iff :
    Maximal_d (ℳ := V) A (filterCode e (SetIdeal.dual J)) ↔ J.IsUltrafilterDual := by
  constructor
  · intro h
    refine ⟨(SetIdeal.dual_neBot_iff J).mp ((code_proper_iff e _).mp h.2.1), ?_⟩
    intro p
    let S : Set X := {i | p i}
    obtain ⟨P, pow⟩ := ZF.exists_powerSet zf A
    rcases maximal_decides_d (ZF.modelsKP zf) pow h (e.contained S) (complement e S) with m | m
    · exact Or.inr ((memberCode e _ S).mp m)
    have he := (memberCode e _ Sᶜ).mp m
    exact Or.inl (J.subset_small (show J.Eventually (· ∈ Sᶜ) from he) fun _ hp hn => hn hp)
  intro h
  apply maximal_of_decides_d (ZF.modelsKP zf) (filterOfCode e _)
    ((code_proper_iff e _).mpr ((SetIdeal.dual_neBot_iff J).mpr h.1))
  intro B D sub diff
  obtain ⟨S, rfl⟩ := e.readSet sub
  have eq := zf.1.eq_of_same_members D (e.ofSet Sᶜ) fun x =>
    (diff x).trans (complement e S x).symm
  rw [eq, memberCode, memberCode]
  rcases h.2 (· ∈ S) with small | large
  · exact Or.inr (show J.Eventually (· ∈ Sᶜ) from
      J.subset_small small fun _ hn => not_not.mp hn)
  exact Or.inl large

theorem ultraCode (h : Maximal_d (ℳ := V) A U) :
    ∃ J : SetIdeal X, J.IsUltrafilterDual ∧ U = filterCode e (SetIdeal.dual J) := by
  obtain ⟨J, _, rfl⟩ := idealOfCode e h.1 h.2.1
  exact ⟨J, (ultra_iff e).mp h, rfl⟩

theorem support_iff (hr : ∀ i, (a i).IsRegular) (below : ∀ i, a i < κ)
    (space : Space (pairs zf) (ordinals.val κ.ord) A (labelCode e a) F)
    (S : Set X) :
    On (pairs zf) (ordinals.val Ordinal.omega0) A F (e.ofSet S) (ordinals.val τ.ord) ↔
      OnSupport a S τ := by
  constructor
  · rintro ⟨inf, cf, U, hu, su, tc⟩
    obtain ⟨J, ultra, rfl⟩ := ultraCode e hu
    have reg := regular_read inf cf
    have h := (memberCode e _ S).mp su
    exact ⟨J, ultra, fun small => (ultra.small_iff_not_eventually _).mp small h,
      (viaScale_iff e hr below space ultra.1 reg).mp tc⟩
  intro hs
  have reg := ((possible_restrict_iff hr S).mpr hs).1
  obtain ⟨J, ultra, pos, tc⟩ := hs
  have h := not_not.mp (mt (ultra.small_iff_not_eventually _).mpr pos)
  exact ⟨ordinals.infinite reg.aleph0_le, ordinals.regular reg, _,
    (ultra_iff e).mpr ultra, (memberCode e _ S).mpr h,
    (viaScale_iff e hr below space ultra.1 reg).mpr tc⟩

theorem possible_iff (hr : ∀ i, (a i).IsRegular) (below : ∀ i, a i < κ)
    (space : Space (pairs zf) (ordinals.val κ.ord) A (labelCode e a) F) :
    On (pairs zf) (ordinals.val Ordinal.omega0) A F A (ordinals.val τ.ord) ↔ Possible a τ := by
  have h := support_iff e (τ := τ) hr below space univ
  rw [univ_eq] at h
  rw [h]
  constructor
  · intro h
    have reg := ((possible_restrict_iff hr univ).mpr h).1
    obtain ⟨J, u, _, tc⟩ := h
    exact ⟨reg, J, u, tc⟩
  rintro ⟨_, J, u, tc⟩
  exact ⟨J, u, u.1, tc⟩

end InfinitaryCombinatorics.DoddJensen.Spectrum
