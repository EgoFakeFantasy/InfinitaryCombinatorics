import InfinitaryCombinatorics.InnerModel.Lists.Delayed
import InfinitaryCombinatorics.InnerModel.Guessing.NativeLocal
import InfinitaryCombinatorics.InnerModel.Presentations

/-! # Reading delayed traces without imposing a coding convention on a row

An internal table can contain arbitrary objects. Retain precisely the
subsets of the ambient ordinal. The width cannot increase, and every
initial segment required by the trace law survives this restriction.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project

open Set Cardinal YesMetaZFC.Model.SmallGraph
open InfinitaryCombinatorics.Jensen InfinitaryCombinatorics.Constructible
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Constructible.Universe
open Ordinal PcfProject
open YesMetaZFC.SetTheory.Ideal
universe u

open ShelahGuessing

variable {χ : Cardinal.{u}} {θ : Ordinal.{u}}

/-- Simultaneous lists for a club of targets of cofinality ω₁.
The lists need not consist of clubs, and the witnessing row can vary
with both the target and the cut. -/
def LateLists (χ : Cardinal.{u}) : Prop :=
  ∃ (Γ : Set (Point (Order.succ χ))) (D : Point (Order.succ χ) →
      Set (Set (Point (Order.succ χ)))), IsClub Γ ∧
    (∀ d ∈ StrictLimitPoints univ, #(D d) ≤ χ) ∧
    ∀ z ∈ Γ, Order.cof (Iio z) = ℵ₁ →
      ∃ B, ClubBelow B z ∧ typeLT B ≤ χ.ord ∧
        ∀ x < z, x ∈ StrictLimitPoints B →
          ∃ d < z, x ≤ d ∧ d ∈ StrictLimitPoints univ ∧ B ∩ Iio x ∈ D d

theorem filtered_width {P : V.{u}.Domain}
    (size : V.CardinalLessOrEqual (pairs zf) P (ordinals.val χ.ord)) :
    #{B : Set θ.ToType | V.mem (subset B) P} ≤ χ := by
  obtain ⟨X,⟨a⟩⟩ := Presents.exists_index P
  let F := {B : Set θ.ToType | V.mem (subset B) P}
  choose f hf using fun B : F => (a.mem (subset B.val)).mp B.property
  refine le_trans (mk_le_of_injective (f := f) ?_) ((a.bound_iff χ).mp size)
  intro i j e
  exact Subtype.ext (subset_inj ((hf i).trans ((congrArg a.code e).trans (hf j).symm)))

theorem point_le_point {x d : θ.ToType} :
    V.MemberSubset (ordinals.point x) (ordinals.point d) ↔ x ≤ d := by
  change V.MemberSubset (ordinals.val (typein LT.lt x)) (ordinals.val (typein LT.lt d)) ↔ _
  rw [ordinals.le]
  rw [← not_lt, typein_lt_typein, not_lt]

theorem lateLists_iff (hc : ℵ₁ ≤ χ) :
    LateLaw (pairs zf) (ordinals.val χ.ord) (ordinals.val (Order.succ χ).ord)
      (ordinals.val (ℵ₁ : Cardinal.{u}).ord) ↔ LateLists χ := by
  let : NoMaxOrder (Point (Order.succ χ)) :=
    Cardinal.noMaxOrder ((aleph_one_le_iff.mp hc).le.trans (Order.le_succ _))
  constructor
  · rintro ⟨G,F,club,rows,hit⟩
    obtain ⟨Γ,rfl⟩ := presented_subset club.1.1
    have hΓ := (ordinals.full_club_iff (inOrdinal Γ)).mp club
    rw [row_subset] at hΓ
    have get (d : Point (Order.succ χ)) : ∃ P, d ∈ StrictLimitPoints univ →
        V.PairMember (pairs zf) (ordinals.point d) P F ∧
          V.CardinalLessOrEqual (pairs zf) P (ordinals.val χ.ord) := by
      by_cases lim : d ∈ StrictLimitPoints univ
      · obtain ⟨P,h⟩ := rows _ (ordinals.point_mem d) (limit_point_iff.mpr lim)
        exact ⟨P,fun _ => h⟩
      exact ⟨F,fun h => (lim h).elim⟩
    choose P hP using get
    refine ⟨Γ,fun d => {B | V.mem (subset B) (P d)},hΓ,
      fun d hd => filtered_width (hP d hd).2,?_⟩
    intro z hz eq
    have lim := limit_of_cof (aleph0_lt_aleph_one.le.trans_eq eq.symm)
    obtain ⟨A,short,cuts⟩ := hit _ ((point_subset_iff _ _).mpr hz)
      (point_cofinality_iff.mpr ⟨lim,congrArg Cardinal.ord eq⟩)
    obtain ⟨B,rfl,c,r⟩ := read_shortClub (χ := χ) lim short
    refine ⟨B,c,r,fun x lt acc => ?_⟩
    obtain ⟨δ,dg,bd,ld,tr⟩ := cuts _ (ordinals.point_lt.mpr lt) ((acc_point_iff lt B).mpr acc)
    obtain ⟨d,dz,rfl⟩ := ordinals.below dg
    have dl := limit_point_iff.mp ld
    obtain ⟨E,ep,e⟩ := tr _ (hP d dl).1
    have em : V.MemberSubset E (ordinals.val (Order.succ χ).ord) :=
      fun v m => inOrdinal B v (((e v).mp m).1)
    obtain ⟨T,rfl⟩ := presented_subset em
    obtain rfl := (trace_point_iff x B T).mp e
    exact ⟨d,dz,point_le_point.mp bd,dl,ep⟩
  rintro ⟨Γ,D,club,rows,hit⟩
  let F := graph ordinals.point (fun x => family (D x))
  have edge (x : Point (Order.succ χ)) :
      V.PairMember (pairs zf) (ordinals.point x) (family (D x)) F :=
    (entry ordinals.point (fun i => family (D i)) _ _).mpr ⟨x,rfl,rfl⟩
  refine ⟨subset Γ,F,?_,?_,?_⟩
  · apply (ordinals.full_club_iff (inOrdinal Γ)).mpr
    rw [row_subset]
    exact club
  · intro δ dm lim
    obtain ⟨d,rfl⟩ := ordinals.points dm
    exact ⟨_,edge d,((familyPresentation (D d)).bound_iff χ).mpr
      (rows d (limit_point_iff.mp lim))⟩
  intro γ gg cf
  obtain ⟨z,hz,rfl⟩ := (mem_subset Γ _).mp gg
  obtain ⟨lim,eq⟩ := point_cofinality_iff.mp cf
  obtain ⟨B,c,r,cuts⟩ := hit z hz (ord_injective eq)
  refine ⟨_,(shortClub_iff (χ := χ) lim B).mpr ⟨c,r⟩,?_⟩
  intro β bg acc
  obtain ⟨x,lt,rfl⟩ := ordinals.below bg
  obtain ⟨d,dz,xd,dl,tr⟩ := cuts x lt ((acc_point_iff lt B).mp acc)
  refine ⟨_,ordinals.point_lt.mpr dz,point_le_point.mpr xd,limit_point_iff.mpr dl,?_⟩
  intro P dp
  obtain ⟨y,e,rfl⟩ := (entry ordinals.point (fun x => family (D x)) _ _).mp dp
  have dy : d = y := ordinals.point_inj e
  subst y
  exact ⟨_,(mem_family _ _).mpr ⟨_,tr,rfl⟩,(trace_point_iff _ _ _).mpr rfl⟩

def DelayedGuessing : Prop :=
  ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → LateLists χ →
    Pr (Order.succ χ) ℵ₁

def MeetingDelayedGuessing : Prop :=
  ∀ χ : Cardinal.{u}, ℵ₁ ≤ χ → H ℵ₁ χ →
    LateLists χ → Pr (Order.succ χ) ℵ₁

theorem delayedMeeting_native_iff :
    V.{u}.SatisfiesSentence delayedMeeting ↔ MeetingDelayedGuessing.{u} := by
  rw [delayedMeeting_iff zf]
  constructor
  · intro h χ hc meet src
    exact localPr_iff.mp (h _ _ _ _ graph_omega
      (ordinals.into (ord_lt_ord.mpr (aleph_one_le_iff.mp hc))) (ordinals.cardinal χ)
      (hartogs χ) graph_one (hasMeeting_iff.mpr meet) ((lateLists_iff hc).mpr src))
  intro h w c m n hw wc cc next one meet src
  obtain rfl := hw.eq_l zf.1 graph_omega
  obtain ⟨χ,rfl⟩ := initial cc
  obtain rfl := unique_hartogs next (hartogs χ)
  obtain rfl := unique_hartogs one graph_one
  have hc := aleph_one_le_iff.mpr (ord_lt_ord.mp (ordinals.lt.mp wc))
  exact localPr_iff.mpr (h χ hc (hasMeeting_iff.mp meet) ((lateLists_iff hc).mp src))

theorem delayed_native_iff :
    V.{u}.SatisfiesSentence delayed ↔ DelayedGuessing.{u} := by
  rw [delayed_iff zf]
  constructor
  · intro h χ hc src
    exact localPr_iff.mp (h _ _ _ _ graph_omega
      (ordinals.into (ord_lt_ord.mpr (aleph_one_le_iff.mp hc))) (ordinals.cardinal χ)
      (hartogs χ) graph_one ((lateLists_iff hc).mpr src))
  intro h w c m n hw wc cc next one src
  obtain rfl := hw.eq_l zf.1 graph_omega
  obtain ⟨χ,rfl⟩ := initial cc
  obtain rfl := unique_hartogs next (hartogs χ)
  obtain rfl := unique_hartogs one graph_one
  have hc := aleph_one_le_iff.mpr (ord_lt_ord.mp (ordinals.lt.mp wc))
  exact localPr_iff.mpr (h χ hc ((lateLists_iff hc).mp src))

theorem meeting_delayed_from_derivation : MeetingDelayedGuessing.{u} :=
  delayedMeeting_native_iff.mp
    (FirstOrderSemantics.sound_l sg_project_zfc delayedMeeting_derives)

theorem delayed_of_ssh_from_derivation (ssh : PCF.ShelahStrong.{u}) : DelayedGuessing.{u} :=
  delayed_native_iff.mp ((implication_iff _ _).mp
    (FirstOrderSemantics.sound_l sg_project_zfc inclusion_delayed_derives)
    (inclusion_ssh_iff.mpr ssh))

theorem delayed_of_no_measurable (h : ¬ HasInnerMeasurable.{u}) : DelayedGuessing.{u} :=
  delayed_native_iff.mp (FirstOrderSemantics.sound_l (nativeModels h) delayed_derives)

end InfinitaryCombinatorics.DoddJensen.Guessing
