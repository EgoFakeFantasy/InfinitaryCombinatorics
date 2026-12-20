import InfinitaryCombinatorics.InnerModel.Spectrum.GammaSentence
import InfinitaryCombinatorics.InnerModel.Spectrum.ReadMeets

/-! # Reading the same carrier, filter and maximum of the spectrum -/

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
variable {X : Type u} {A F : V.{u}.Domain} (e : Presents X A)
  {a : X → Cardinal.{u}} {μ θ σ τ : Cardinal.{u}}

theorem distinct_iff (below : ∀ i, a i < μ) :
    V.IsSetInjectionFromTo (pairs zf) (labelCode e a) A (ordinals.val μ.ord) ↔
      Function.Injective a := by
  constructor
  · intro inj i j eq
    have h := labelEntry e a i
    rw [eq] at h
    exact e.inj (inj.2 _ _ _ h (labelEntry e a j))
  intro inj
  refine ⟨labelFn e below, ?_⟩
  intro x y r xr yr
  obtain ⟨i, rfl, rfl⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp xr
  obtain ⟨j, rfl, eq⟩ := (entry e.code (fun i => ordinals.val (a i).ord) _ _).mp yr
  exact congrArg e.code (inj (ord_injective (ordinals.injective eq)))

theorem greatest_iff (hr : ∀ i, (a i).IsRegular) (below : ∀ i, a i < μ)
    (space : Space (pairs zf) (ordinals.val μ.ord) A (labelCode e a) F) :
    Greatest (pairs zf) (ordinals.val Ordinal.omega0) A F (ordinals.val τ.ord) ↔
      IsGreatest {ν | Possible a ν} τ := by
  constructor
  · rintro ⟨val, high⟩
    exact ⟨(possible_iff e hr below space).mp val, fun _ h =>
      ord_le_ord.mp (ordinals.le.mp (high _ ((possible_iff e hr below space).mpr h)))⟩
  rintro ⟨val, high⟩
  refine ⟨(possible_iff e hr below space).mpr val, ?_⟩
  intro b onB
  obtain ⟨ν, rfl⟩ := initial onB.1.1
  exact ordinals.le.mpr (ord_le_ord.mpr (high ((possible_iff e hr below space).mp onB)))

theorem gamma_read (hm : μ.IsSingular) :
    Gamma (pairs zf) (ordinals.val Ordinal.omega0) (ordinals.val μ.ord)
      (ordinals.val θ.ord) (ordinals.val σ.ord) (ordinals.val τ.ord) ↔
      GammaRepresentable μ θ σ τ := by
  constructor
  · rintro ⟨mt, inf, cf, B, b, U, G, size, inj, lab, prog, fil, pr, closed, sees, sp, sc, high⟩
    have reg := regular_read inf cf
    obtain ⟨Y, ⟨q⟩⟩ := present B
    obtain ⟨c, hr, below, rfl⟩ := labels_read q lab
    obtain ⟨J, proper, rfl⟩ := idealOfCode q fil pr
    exact ⟨hm, ord_lt_ord.mp (ordinals.lt.mp mt), reg, Y, c, J, q.smaller_iff.mp size,
      (distinct_iff q below).mp inj, hr, (progressive_iff q).mp prog, below, proper,
      (meets_iff q).mp closed, (sees_iff q).mp sees,
      (viaScale_iff q hr below sp proper reg).mp sc, (greatest_iff q hr below sp).mp high⟩
  rintro ⟨_, mt, reg, Y, c, J, size, inj, hr, prog, below, proper, closed, sees, sc, high⟩
  obtain ⟨q⟩ := presentType Y
  obtain ⟨G, sp⟩ := spaceExists sg_project_zfc (ordinals.val μ.ord)
    (ordinals.val (#Y).ord) (labelCode q c)
  exact ⟨ordinals.into (ord_lt_ord.mpr mt), ordinals.infinite reg.aleph0_le, ordinals.regular reg,
    _, labelCode q c, filterCode q (SetIdeal.dual J), G, q.smaller_iff.mpr size,
    (distinct_iff q below).mpr inj, labels_of_regular q hr below, (progressive_iff q).mpr prog,
    filterOfCode q _, (code_proper_iff q _).mpr ((SetIdeal.dual_neBot_iff J).mpr proper),
    (meets_iff q).mpr closed, (sees_iff q).mpr sees, sp, (viaScale_iff q hr below sp proper reg).mpr sc,
    (greatest_iff q hr below sp).mpr high⟩

end InfinitaryCombinatorics.DoddJensen.Spectrum
