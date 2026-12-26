import InfinitaryCombinatorics.InnerModel.Lists.Weak
import InfinitaryCombinatorics.InnerModel.Lists.ReadRows

/-! # Recovering arbitrary families of square clubs

The width witnesses are internal injections. On the way back a single
graph with exactly the limit ordinals as domain is used, so values on
the unused (zero and successor) rows need no assumptions.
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


variable {χ : Cardinal.{u}} {θ : Ordinal.{u}} {S F : V.{u}.Domain}

def familySequence (D : θ.ToType → Set (Set θ.ToType)) : V.{u}.Domain :=
  graph (fun x : Universe.Limits θ => ordinals.point x.val) (fun x => family (D x.val))

theorem familySequence_entry (D : θ.ToType → Set (Set θ.ToType)) (x : θ.ToType)
    (hx : x ∈ StrictLimitPoints univ) :
    Rd_entry_d (ordinals.point x) (family (D x)) (familySequence D) :=
  (entry (fun t : Universe.Limits θ => ordinals.point t.val) (fun t => family (D t.val)) _ _).mpr
    ⟨⟨x,hx⟩,rfl,rfl⟩

theorem familySequence_function (lim : Jensen.Width.Limits (ordinals.val θ) S)
    {P Q : V.{u}.Domain} (p : V.IsPowerSetOf P (ordinals.val θ)) (q : V.IsPowerSetOf Q P)
    (D : θ.ToType → Set (Set θ.ToType)) : Fn0_d S Q (familySequence D) := by
  let f := fun x : Universe.Limits θ => ordinals.point x.val
  let g := fun x : Universe.Limits θ => family (D x.val)
  have dom a : V.mem a S ↔ ∃ x, a = f x := by
    constructor
    · intro m
      obtain ⟨x,rfl⟩ := ordinals.points ((lim a).mp m).1
      exact ⟨⟨x,(ordinals.at_limit lim x).mp m⟩,rfl⟩
    rintro ⟨x,rfl⟩
    exact (ordinals.at_limit lim _).mpr x.property
  have cod x : V.mem (g x) Q := by
    apply (q _).mpr
    intro b hb
    obtain ⟨B,_,rfl⟩ := (mem_family _ _).mp hb
    exact (p _).mpr (inOrdinal B)
  exact Universe.function (fun _ _ e => Subtype.ext (ordinals.point_inj e)) dom cod

/-- The bound may be an initial ordinal only in an inner model. -/
def CoherentFamilies (α : Ordinal.{u}) (D : θ.ToType → Set (Set θ.ToType)) : Prop :=
  ∀ x ∈ StrictLimitPoints (univ : Set θ.ToType), (D x).Nonempty ∧
    ∀ c ∈ D x, ClubBelow c x ∧ typeLT c ≤ α ∧
      ∀ y < x, y ∈ StrictLimitPoints c → c ∩ Iio y ∈ D y

variable {α : Ordinal.{u}}

theorem read_familySequence (lim : Jensen.Width.Limits (ordinals.val θ) S)
    (fam : Jensen.Width.Families zf (ordinals.val α) (ordinals.val θ) S F) :
    ∃ D : θ.ToType → Set (Set θ.ToType), F = familySequence D ∧
      CoherentFamilies α D ∧ ∀ x ∈ StrictLimitPoints univ, #(D x) ≤ #(α.ToType) := by
  have get (x : θ.ToType) : ∃ A : Set (Set θ.ToType), x ∈ StrictLimitPoints univ →
      Rd_entry_d (ordinals.point x) (family A) F ∧ #A ≤ #(α.ToType) ∧
        ∀ B ∈ A, ClubBelow B x ∧ typeLT B ≤ α := by
    by_cases hx : x ∈ StrictLimitPoints univ
    · have h := fam
      obtain ⟨_,_,_,_,fn,_⟩ := fam
      obtain ⟨P,_,xp⟩ := fn.2.1 _ ((ordinals.at_limit lim x).mpr hx)
      have row := row_of_families zf (ordinals.ordinal _) (ordinals.ordinal _) lim h xp
      obtain ⟨A,rfl,bound,rows⟩ := (listRowOrdinal_iff hx).mp row
      exact ⟨A,fun _ => ⟨xp,bound,rows⟩⟩
    exact ⟨∅,fun h => (hx h).elim⟩
  choose D hD using get
  obtain ⟨P,Q,p,q,fn,all⟩ := fam
  have ff := fn0_function_l (ZF.modelsKP zf) fn
  have gf := fn0_function_l (ZF.modelsKP zf) (familySequence_function lim p q D)
  have same : F = familySequence D := by
    apply ff.1.1.eq_of_pairMember_iff zf.1 gf.1.1
    intro a b
    constructor
    · intro h
      have m := ff.input_mem_of_pairMember h
      obtain ⟨x,rfl⟩ := ordinals.points ((lim a).mp m).1
      have hx := (ordinals.at_limit lim x).mp m
      rw [ff.1.2 _ _ _ h (hD x hx).1]
      exact familySequence_entry D x hx
    · intro h
      have m := gf.input_mem_of_pairMember h
      obtain ⟨x,rfl⟩ := ordinals.points ((lim a).mp m).1
      have hx := (ordinals.at_limit lim x).mp m
      rw [gf.1.2 _ _ _ h (familySequence_entry D x hx)]
      exact (hD x hx).1
  refine ⟨D,same,fun x hx => ?_,fun x hx => (hD x hx).2.1⟩
  obtain ⟨xp,_,valid⟩ := hD x hx
  obtain ⟨⟨a,ap⟩,_,rows⟩ := all _ _ xp
  obtain ⟨B,hB,_⟩ := (mem_family _ _).mp ap
  refine ⟨⟨B,hB⟩,fun A ha => ⟨(valid A ha).1,(valid A ha).2,fun y yx acc => ?_⟩⟩
  have adm := rows _ ((mem_family _ _).mpr ⟨A,ha,rfl⟩)
  have atY := (Jensen.Square.acc_iff (ordinals.point_lt.mpr yx)).mpr
    ((acc_point_iff yx A).mpr acc)
  obtain ⟨ys,T,C,yt,ct,cut⟩ := adm.2.2 _ atY
  have hy := (ordinals.at_limit lim y).mp ys
  have te := ff.1.2 _ _ _ yt (hD y hy).1
  subst T
  obtain ⟨R,hr,rfl⟩ := (mem_family _ _).mp ct
  exact (trace_point_iff _ _ _).mp cut ▸ hr


theorem write_familySequence {D : θ.ToType → Set (Set θ.ToType)}
    (lim : Jensen.Width.Limits (ordinals.val θ) S)
    (sq : CoherentFamilies α D) (width : ∀ x ∈ StrictLimitPoints univ, #(D x) ≤ #(α.ToType)) :
    Jensen.Width.Families zf (ordinals.val α) (ordinals.val θ) S (familySequence D) := by
  obtain ⟨P,p⟩ := ZF.exists_powerSet zf (ordinals.val θ)
  obtain ⟨Q,q⟩ := ZF.exists_powerSet zf P
  have fn := familySequence_function lim p q D
  refine ⟨P,Q,p,q,fn,fun a B h => ?_⟩
  obtain ⟨x,rfl⟩ := ordinals.points ((lim a).mp (fn.bound_l h).1).1
  have hx := (ordinals.at_limit lim x).mp (fn.bound_l h).1
  have ee := Jensen.Transitions.value_unique fn h (familySequence_entry D x hx)
  subst B
  obtain ⟨A,ha⟩ := (sq x hx).1
  refine ⟨⟨_,(mem_family _ _).mpr ⟨A,ha,rfl⟩⟩, ((familyPresentation _).le_iff (Presents.ordinal α)).mpr
    (width _ hx), fun b hb => ?_⟩
  obtain ⟨C,hc,rfl⟩ := (mem_family _ _).mp hb
  obtain ⟨cl,short,coh⟩ := (sq x hx).2 C hc
  have club := (shortOrdinal_iff (α := α) hx C).mpr ⟨cl,short⟩
  obtain ⟨τ,r,rank,le⟩ := club.2
  refine ⟨Jensen.Square.club_iff.mpr club.1,short_of_rank zf le rank,fun y acc => ?_⟩
  obtain ⟨z,lt,rfl⟩ := ordinals.below acc.1
  have ha := (acc_point_iff lt C).mp ((Jensen.Square.acc_iff acc.1).mp acc)
  have hz := strictLimitPoints_mono (subset_univ C) ha
  exact ⟨(ordinals.at_limit lim z).mpr hz,_,_,familySequence_entry D z hz,
    (mem_family _ _).mpr ⟨_,coh z lt ha,rfl⟩,(trace_point_iff _ _ _).mpr rfl⟩

theorem weakGraphOrdinal_iff :
    (∃ S, Jensen.Width.Limits (ordinals.val θ) S ∧
      Jensen.Width.Families zf (ordinals.val α) (ordinals.val θ) S F) ↔
    ∃ D : θ.ToType → Set (Set θ.ToType), F = familySequence D ∧
      CoherentFamilies α D ∧ ∀ x ∈ StrictLimitPoints univ, #(D x) ≤ #(α.ToType) := by
  constructor
  · rintro ⟨S,lim,fam⟩
    exact read_familySequence lim fam
  · rintro ⟨D,rfl,sys,w⟩
    obtain ⟨S,lim⟩ := Jensen.Square.limits zf _ (ordinals.ordinal θ)
    exact ⟨S,lim,write_familySequence lim sys w⟩

theorem weakGraph_iff :
    (∃ S, Jensen.Width.Limits (ordinals.val θ) S ∧
      Jensen.Width.Families zf (ordinals.val χ.ord) (ordinals.val θ) S F) ↔
    ∃ D : θ.ToType → Set (Set θ.ToType), F = familySequence D ∧
      SquareSystem χ D ∧ ∀ x ∈ StrictLimitPoints univ, #(D x) ≤ χ := by
  rw [weakGraphOrdinal_iff,mk_ord_toType]
  rfl

theorem weakAt_iff :
    WeakAt zf (ordinals.val χ.ord) (ordinals.val (Order.succ χ).ord) ↔ WeakSquare χ := by
  constructor
  · rintro ⟨S,lim,F,fam⟩
    obtain ⟨D,_,sq,w⟩ := weakGraph_iff.mp ⟨S,lim,fam⟩
    exact ⟨D,sq,w⟩
  · rintro ⟨D,sys,w⟩
    obtain ⟨S,lim,fam⟩ := (weakGraph_iff (F := familySequence D)).mpr ⟨D,rfl,sys,w⟩
    exact ⟨S,lim,_,fam⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
