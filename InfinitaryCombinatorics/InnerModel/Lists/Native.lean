import InfinitaryCombinatorics.InnerModel.Lists.ReadRows
import InfinitaryCombinatorics.InnerModel.Lists.Regular
import InfinitaryCombinatorics.Principles.CoherentLists.Regular

/-! # Bidirectional interpretation of the list theorem

The entire list at a limit point is read at once. The original
formula does not impose a function law away from the tested points.
We can choose one admissible row at each limit since its trace clause
is required for every related row.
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

variable {χ : Cardinal.{u}} {θ δ : Ordinal.{u}}

def ClubListsAt (χ : Cardinal.{u}) (θ δ : Ordinal.{u}) : Prop :=
  ∃ F : θ.ToType → Set (Set θ.ToType),
    (∀ x ∈ StrictLimitPoints univ, #(F x) ≤ χ ∧
      ∀ B ∈ F x, ClubBelow B x ∧ typeLT B ≤ χ.ord) ∧
    ∀ z ∈ StrictLimitPoints univ, (Order.cof (Iio z)).ord = δ →
      ∃ A, ClubBelow A z ∧ typeLT A ≤ χ.ord ∧
        ∀ x < z, x ∈ StrictLimitPoints A → A ∩ Iio x ∈ F x

theorem listLaw_iff :
    ListLaw (pairs zf) (ordinals.val χ.ord) (ordinals.val θ) (ordinals.val δ) ↔
      ClubListsAt χ θ δ := by
  constructor
  · rintro ⟨D,rows,hit⟩
    have get (x : θ.ToType) : ∃ F : Set (Set θ.ToType), x ∈ StrictLimitPoints univ →
        V.PairMember (pairs zf) (ordinals.point x) (family F) D ∧ #F ≤ χ ∧
          ∀ B ∈ F, ClubBelow B x ∧ typeLT B ≤ χ.ord := by
      by_cases lim : x ∈ StrictLimitPoints univ
      · obtain ⟨P,xp,row⟩ := rows _ (ordinals.point_mem x) (limit_point_iff.mpr lim)
        obtain ⟨F,rfl,size,ok⟩ := (listRow_iff lim).mp row
        exact ⟨F,fun _ => ⟨xp,size,ok⟩⟩
      exact ⟨∅,fun h => (lim h).elim⟩
    choose F hF using get
    refine ⟨F,fun x hx => (hF x hx).2,fun z hz eq => ?_⟩
    obtain ⟨A,c,r,cut⟩ := hit _ (ordinals.point_mem z) (point_cofinality_iff.mpr ⟨hz,eq⟩)
    obtain ⟨B,rfl,club,ht⟩ := read_shortClub (χ := χ) hz (A := A) ⟨c,r⟩
    refine ⟨B,club,ht,fun x lt hx => ?_⟩
    have lim := strictLimitPoints_mono (subset_univ B) hx
    obtain ⟨P,hP,tr⟩ := cut _ (ordinals.point_lt.mpr lt) ((acc_point_iff lt B).mpr hx)
      _ (hF x lim).1
    obtain ⟨E,he,rfl⟩ := (mem_family _ _).mp hP
    exact (trace_point_iff _ _ _).mp tr ▸ he
  · rintro ⟨F,rows,hit⟩
    let D := graph ordinals.point (fun x => family (F x))
    have edge (x : θ.ToType) :
        V.PairMember (pairs zf) (ordinals.point x) (family (F x)) D :=
      (entry ordinals.point (fun x => family (F x)) _ _).mpr ⟨x,rfl,rfl⟩
    refine ⟨D,?_,?_⟩
    · intro b bt lim
      obtain ⟨x,rfl⟩ := ordinals.points bt
      have hx := limit_point_iff.mp lim
      exact ⟨_,edge x,(listRow_iff hx).mpr ⟨F x,rfl,rows x hx⟩⟩
    intro g gt cf
    obtain ⟨z,rfl⟩ := ordinals.points gt
    obtain ⟨hz,eq⟩ := point_cofinality_iff.mp cf
    obtain ⟨B,c,r,tr⟩ := hit z hz eq
    have read := (shortClub_iff (χ := χ) hz B).mpr (show ClubBelow B z ∧ typeLT B ≤ χ.ord from ⟨c,r⟩)
    refine ⟨_,read.1,read.2,fun b bg acc P bp => ?_⟩
    obtain ⟨x,lt,rfl⟩ := ordinals.below bg
    obtain ⟨y,e,rfl⟩ := (entry ordinals.point (fun x => family (F x)) _ _).mp bp
    have xy : x = y := ordinals.point_inj e
    subst y
    exact ⟨_,(mem_family _ _).mpr ⟨_,tr x lt ((acc_point_iff lt B).mp acc),rfl⟩,
      (trace_point_iff _ _ _).mpr rfl⟩

theorem coherentLists_iff :
    ListLaw (pairs zf) (ordinals.val χ.ord) (ordinals.val (Order.succ χ).ord)
      (ordinals.val (ℵ₁ : Cardinal.{u}).ord) ↔ CoherentLists χ := by
  rw [listLaw_iff]
  constructor
  · rintro ⟨F,rows,hit⟩
    exact ⟨F,rows,fun z hz => hit z
      (limit_of_cof (aleph0_lt_aleph_one.le.trans_eq hz.symm)) (congrArg Cardinal.ord hz)⟩
  · rintro ⟨F,rows,hit⟩
    exact ⟨F,rows,fun z _ hz => hit z (ord_injective hz)⟩

def RegularLists : Prop :=
  ∀ χ : Cardinal.{u}, ℵ₀ < χ → χ.IsRegular →
    ∀ δ : Ordinal.{u}, omega0 ≤ δ → δ < χ.ord → ClubListsAt χ (Order.succ χ).ord δ

theorem regularLists_native_iff :
    V.{u}.SatisfiesSentence regularLists ↔ RegularLists.{u} := by
  rw [regularLists_iff zf]
  constructor
  · intro h κ big hr δ lower upper
    exact listLaw_iff.mp (h _ _ _ _ ordinals.omega (ordinals.into (omega0_lt_ord.mpr big))
      (ordinals.regular hr) (hartogs κ) (ordinals.le.mpr lower) (ordinals.into upper))
  · intro h w a t b hw wa reg next wb ba
    obtain rfl := hw.eq_l zf.1 ordinals.omega
    obtain ⟨κ,rfl⟩ := initial reg.isCardinal
    obtain rfl := unique_hartogs next (hartogs κ)
    obtain ⟨δ,lt,rfl⟩ := (ordinals.members _ _).mp ba
    have big := omega0_lt_ord.mp (ordinals.lt.mp wa)
    have hr : κ.IsRegular :=
      ⟨big.le,(ord_injective (ordinals.injective (cofinality_read reg))).le⟩
    exact listLaw_iff.mpr (h κ big hr δ (ordinals.le.mp wb) lt)

theorem regularLists_from_derivation : RegularLists.{u} :=
  regularLists_native_iff.mp (FirstOrderSemantics.sound_l sg_project_zfc regularLists_derives)

end InfinitaryCombinatorics.DoddJensen.Guessing
