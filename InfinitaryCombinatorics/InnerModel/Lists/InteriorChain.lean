import InfinitaryCombinatorics.InnerModel.Lists.CatalogueCuts
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWitnessChain

/-! # Approachability at an interior regular cut

Here the ordinal is an element of an active level. It need not be
the ordinal height of that level. Use the monotone graph construction
of YesMetaZFC and separate its bounded history inside the level.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {χ β B U A c : M.Domain}

private set_predicate SeenPrefix / seenPrefix_m (χ v D i a y) in M :=
  ⟪y ⊆ a ∧ ∃ j ∈ i, ∀ z ∈ a, z ∈ y ↔ ∃ r ∈ j, Ra_seen_d(χ,v,D,r,z)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

/-- Read the early rows up to the first prefix with union a. All
parameters used for separation belong to U. -/
theoremₛ RegularCut.chain (cut : RegularCut (M := M) U β)
    (oc : M.IsOrdinal c) (lu : Ja_value_d A c U) (low : M.MemberSubset β U)
    (lc : M.IsLimitOrdinal χ) (cb : M.mem χ β) (t : Ra_chain_d k χ β U B) :
    ∃ C, Ra_approach_d k χ β U C := by
  have ob := cut.1.1
  have bound p (pb : M.mem p B) :
      ∃ v, M.mem v β ∧ ∀ i y, M.mem i χ → M.mem y β → Rd_entry_d i y p → M.mem y v := by
    haveₛ⟨v,vb,bd⟩ := cut.2 χ cb p (t.graph p pb).1
      (fun x y z xy xz r => by rw [(t.graph p pb).2.2 x y z xy xz])
    exact ⟨v,vb,fun i y ic yb => bd i ic y yb⟩
  haveₛ⟨P,rows,read⟩ := t.rows_l Z ob cut.1.2.1 bound
  haveₛ⟨C,club,short,window⟩ := rows.club_l I Z lc ob
  refine ⟨C,club,short,?_⟩
  intro ξ ξb
  haveₛ⟨i,a,ic,ab,un,view⟩ := window ξ ξb
  haveₛ⟨p,pb,h,hc,w,wb,hw,aw⟩ := t.cofinal a ab
  haveₛ⟨D,du,hist⟩ := t.history p pb
  haveₛ⟨v,vb,bd⟩ := bound p pb
  have high : Ra_reach_d χ β p a := ⟨h,hc,w,wb,hw,(ob.mem wb).transitive a aw⟩
  have cell r (ri : M.mem r i) z (za : M.mem z a) :
      Rd_entry_d r z P ↔ Ra_seen_d χ v D r z := by
    have rc := lc.1.transitive i ic r ri
    have miss (hit : Ra_seen_d χ β B r a) : False :=
      KP.mem_irrefl_d k a ((un a).mpr ⟨ab,r,ri,(read r a rc ab).mpr hit⟩)
    exact (read r z rc (ob.transitive a ab z za)).trans
      (t.local_l Z ob pb hist vb bd high rc miss ((ob.mem ab).transitive z za))
  have early y : SeenPrefix χ v D i a y ↔ M.mem y C ∧ M.mem y ξ := by
    rw [view y]
    constructor
    · rintro ⟨sub,j,ji,seen⟩
      refine ⟨j,ji,fun z => ⟨fun zy => ?_,?_⟩⟩
      · have za := sub z zy
        haveₛ⟨r,rj,rz⟩ := (seen z za).mp zy
        exact ⟨ob.transitive a ab _ za,r,rj,(cell r ((lc.1.mem ic).transitive j ji r rj) z za).mpr rz⟩
      · rintro ⟨zb,r,rj,rz⟩
        have ri := (lc.1.mem ic).transitive j ji r rj
        have za := (un z).mpr ⟨zb,r,ri,rz⟩
        exact (seen z za).mpr ⟨r,rj,(cell _ ri _ za).mp rz⟩
    rintro ⟨j,ji,hj⟩
    refine ⟨?_,j,ji,fun z za => ?_⟩
    · intro z zy
      haveₛ⟨zb,r,rj,rz⟩ := (hj z).mp zy
      exact (un z).mpr ⟨zb,r,(lc.1.mem ic).transitive j ji _ rj,rz⟩
    exact (hj z).trans ((and_iff_right (ob.transitive a ab z za)).trans
      (exists_congr fun r => and_congr_right fun rj =>
        cell r ((lc.1.mem ic).transitive j ji _ rj) z za))
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ set! (y χ v D i a) ⟪⌜seenPrefix_m⌝ₚ(χ,v,D,i,a,y)⟫
    delta0 := deltaₛ .conj (.atom ..) (.existsMem _ (.forallMem _
      (.iff (.mem ..) (.existsMem _ (ra_seen_delta_l ..))))) }
  let ρ : Env M 5 := ⟨fun j => [χ,v,D,i,a].get j,fun _ => U⟩
  have sat y : φ.toUnarySchema.denote ρ y ↔ SeenPrefix χ v D i a y := readₛ seenPrefix_sat_l Z.1 ..
  haveₛ⟨E,eu,sep⟩ := ja_separation_l Z oc lu (low _ ξb) φ ρ
    (by rowₛ [low _ cb,low _ vb,du,low _ (ob.transitive _ cb _ ic),low _ ab])
  exact ⟨E,eu,fun y => (sep y).trans ((and_congr_right fun _ => (sat y).trans (early y)).trans
    ⟨fun z => z.2,fun z => ⟨z.2,z⟩⟩)⟩

theoremₛ short_of_approach {C : M.Domain} (h : Ra_approach_d k χ β U C) : ShortCuts I χ β U :=
  ⟨C,⟨h.1,h.2.1⟩,fun v vb _ => h.2.2 v vb⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
