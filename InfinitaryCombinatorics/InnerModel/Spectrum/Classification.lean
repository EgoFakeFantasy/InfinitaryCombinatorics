import InfinitaryCombinatorics.InnerModel.Spectrum.Coordinate
import InfinitaryCombinatorics.InnerModel.Spectrum.LargeDomain
import InfinitaryCombinatorics.InnerModel.Spectrum.LeastCut

/-! # Computing a given ultraproduct

The threshold equivalence records exactly which initial segments belong
to the ultrafilter. It is used by the generator calculation.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Spectrum
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open FilterZF
open Products

/-- Only the large strict initial segment is relevant in the limit
case. Either the tail law or the pseudopower calculation supplies this
scale. The two constructions use different input filters. -/
def LimitScales (I : kpair_convention_l.Interpretation M) : Prop :=
  ∀ {w κ X a F μ θ U D}, M.IsOmega w → M.IsOrdinal κ → Labels I w κ X a →
    Progressive I X a → Space I κ X a F → Maximal_d X U → M.mem D U →
    Below I X a μ D → Accumulates I a μ → Sees I μ a U →
    M.IsHartogsNumber I θ μ → ViaScale I U F θ

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ X a F μ θ U D : M.Domain}

theoremₛ atCoordinate (lab : Labels I w κ X a) (ultra : Maximal_d X U)
    (du : M.mem D U) (fibre : Fibre I X a μ D) {σ B}
    (cut : AtMost I X a σ B) : M.mem B U ↔ M.MemberSubset μ σ := by
  constructor
  · intro bu
    obtain_dep ⟨Y, yu, yd, yb⟩ := ultra.1.2.2.2 D B du bu
    obtain_dep ⟨i, iy⟩ := ultra.2.1 Y yu
    exact membersAtMost C lab cut (yb i iy) ((fibre i).mp (yd i iy)).2
  intro sub
  exact ultra.1.2.2.1 D B du (fun i id =>
    (cut i).mpr ⟨((fibre i).mp id).1, μ, ((fibre i).mp id).2, sub⟩)
    (fun i m => ((cut i).mp m).1)

theoremₛ atLimit (lab : Labels I w κ X a) (ultra : Maximal_d X U)
    (du : M.mem D U) (low : Below I X a μ D) (sees : Sees I μ a U)
    (sing : M.IsSingularCardinal I μ) (next : M.IsHartogsNumber I θ μ)
    {σ B} (reg : M.IsCofinality I σ σ) (cut : AtMost I X a σ B) :
    M.mem B U ↔ M.MemberSubset θ σ := by
  have om := sing.1.1
  constructor
  · intro bu
    have ms : M.mem μ σ := by
      rcases KP.ordinal_trichotomy_l K om reg.1.1 with eq | ms | sm
      · subst σ
        obtain_dep ⟨δ, dm, cf⟩ := sing.2
        rcases reg.2.2 δ cf.2.1 with eq | md
        · subst δ
          exact (KP.mem_irrefl_d K μ dm).elim
        exact (KP.mem_irrefl_d K μ (om.transitive δ dm μ md)).elim
      · exact ms
      obtain_dep ⟨Y, yu, high⟩ := sees σ sm
      obtain_dep ⟨P, pu, pb, py⟩ := ultra.1.2.2.2 B Y bu yu
      obtain_dep ⟨i, ip⟩ := ultra.2.1 P pu
      obtain_dep ⟨r, ir, sr⟩ := high i (py i ip)
      exact (KP.mem_irrefl_d K σ (membersAtMost C lab cut (pb i ip) ir σ sr)).elim
    rcases KP.ordinal_trichotomy_l K next.1 reg.1.1 with eq | ts | st
    · exact eq ▸ fun _ h => h
    · exact reg.1.1.transitive θ ts
    exact (ZF.cardinal_not_le_member_l I Z reg.1 ms ((next.2 σ reg.1.1).mp st)).elim
  intro sub
  have mt := (next.2 μ om).mpr (ZF.exists_inclusionInjection Z I (source := μ) (fun _ h => h))
  refine ultra.1.2.2.1 D B du ?_ (fun i m => ((cut i).mp m).1)
  intro i id
  obtain_dep ⟨ix, r, ir, rm⟩ := (low i).mp id
  exact (cut i).mpr ⟨ix, r, ir, reg.1.1.transitive r
    (sub r (next.1.transitive μ mt r rm))⟩

theoremₛ successorInfo (hw : M.IsOmega w) (sing : M.IsSingularCardinal I μ)
    (next : M.IsHartogsNumber I θ μ) :
    M.IsInfiniteCardinal I w θ ∧ M.IsCofinality I θ θ := by
  have wm := dj_singular_uncountable_l Z hw sing
  have inf : M.IsInfiniteCardinal I w μ :=
    ⟨sing.1, ZF.exists_inclusionInjection Z I (sing.1.1.transitive w wm)⟩
  have reg := ZFC.hartogs_regular_l I C hw inf next
  have mt := (next.2 μ sing.1.1).mpr
    (ZF.exists_inclusionInjection Z I (source := μ) (fun _ h => h))
  exact ⟨⟨reg.1, ZF.exists_inclusionInjection Z I
    (next.1.transitive w (next.1.transitive μ mt w wm))⟩, reg⟩

theoremₛ limitsOfTails (law : TailLaw I) : LimitScales I := by
  intro w κ X a F μ θ U D hw ord lab prog space ultra du cut acc sees next
  exact limitScale C law hw ord lab prog space ultra.1 du cut acc sees next

theoremₛ classifyWith (law : LimitScales I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (ultra : Maximal_d X U) :
    ∃ τ, M.IsInfiniteCardinal I w τ ∧ M.IsCofinality I τ τ ∧ ViaScale I U F τ ∧
      Expected I a τ ∧ ∀ σ B, M.IsCofinality I σ σ → AtMost I X a σ B →
        (M.mem B U ↔ M.MemberSubset τ σ) := by
  obtain_dep ⟨r, om, ⟨A, au, cut⟩, sees⟩ := least C ord lab ultra
  rcases casesOfCut C hw lab ultra om cut au sees with ⟨B, bu, fibre⟩ | ⟨acc, B, bu, low⟩
  · obtain_dep ⟨i, ib⟩ := ultra.2.1 B bu
    have ir := ((fibre i).mp ib).2
    have info := lab.2 i r ir
    exact ⟨r, info.1, info.2, coordinateScale C hw ord lab prog space fibre ultra.2.1 bu,
      Or.inl ⟨i, ir⟩, fun _ _ _ atMost => atCoordinate C lab ultra bu fibre atMost⟩
  obtainₛ b, res := ⟪a ↾ B⟫ using I via Z
  obtain_dep ⟨labels, co⟩ := restrictLabels C lab low acc res
  have sing := (singular C lab prog acc low labels co).1
  obtain_dep ⟨t, next⟩ := ZF.exists_hartogsNumber Z I r
  have info := successorInfo C hw sing next
  exact ⟨t, info.1, info.2, law hw ord lab prog space ultra bu low acc sees next,
    Or.inr ⟨r, acc, next⟩, fun _ _ reg atMost => atLimit C lab ultra bu low sees sing next reg atMost⟩

theoremₛ classify (law : TailLaw I) (hw : M.IsOmega w) (ord : M.IsOrdinal κ)
    (lab : Labels I w κ X a) (prog : Progressive I X a) (space : Space I κ X a F)
    (ultra : Maximal_d X U) :
    ∃ τ, M.IsInfiniteCardinal I w τ ∧ M.IsCofinality I τ τ ∧ ViaScale I U F τ ∧
      Expected I a τ ∧ ∀ σ B, M.IsCofinality I σ σ → AtMost I X a σ B →
        (M.mem B U ↔ M.MemberSubset τ σ) :=
  classifyWith C (limitsOfTails C law) hw ord lab prog space ultra

end InfinitaryCombinatorics.DoddJensen.Spectrum
