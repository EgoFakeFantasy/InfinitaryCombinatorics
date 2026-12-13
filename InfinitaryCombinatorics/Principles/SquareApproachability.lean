import InfinitaryCombinatorics.Principles.Approachability

/-! Weak square implies approachability. For a fixed order type use
the same cofinal set of ranks in every club. Selection by rank commutes
with taking initial segments, so the thin cut families still suffice.
A diagonal union then combines the order types. -/
namespace InfinitaryCombinatorics
open Set Cardinal Ordinal
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X]

namespace PCF

private theorem rank_prefix {s : Set X} (x : s) :
    typein LT.lt x = typeLT ↥(s ∩ Iio x.val) := by
  rw [← type_Iio_lt,type_eq]
  let e : Iio x ≃ ↥(s ∩ Iio x.val) :=
    ⟨fun y => ⟨y.val.val,y.val.property,y.property⟩,
     fun y => ⟨⟨y.val,y.property.1⟩,y.property.2⟩,fun _ => rfl,fun _ => rfl⟩
  exact ⟨⟨e,Iff.rfl⟩⟩

variable {Z : Type u} [LinearOrder Z] [WellFoundedLT Z]

/-- Select points by their ranks in the source set. -/
def byRank {i : Z} (A : Set (Iio i)) (s : Set X) : Set X :=
  {x ∈ s | ∃ a ∈ A, typeLT ↥(s ∩ Iio x) = typein LT.lt a}

theorem byRank_cut {i : Z} (A : Set (Iio i)) (s : Set X) (y : X) :
    byRank A (s ∩ Iio y) = byRank A s ∩ Iio y := by
  ext x
  by_cases h : x < y
  · have he : (s ∩ Iio y) ∩ Iio x = s ∩ Iio x := by
      rw [inter_assoc,inter_eq_self_of_subset_right (Iio_subset_Iio h.le)]
    have hr := congrArg (fun t : Set X => typeLT t) he
    change typeLT ↥((s ∩ Iio y) ∩ Iio x) = typeLT ↥(s ∩ Iio x) at hr
    simp only [byRank,mem_setOf_eq,mem_inter_iff,mem_Iio,h,and_true,hr]
  · simp [byRank,h]

private theorem thin_byRank {i : Z} {δ : X} {s : Set X} (hs : s ⊆ Iio δ)
    (hl : δ ∈ PcfProject.StrictLimitPoints s) (he : typeLT s = typeLT (Iio i))
    {A : Set (Iio i)} (ha : IsCofinal A) (ho : typeLT A = (Order.cof (Iio i)).ord) :
    δ ∈ PcfProject.StrictLimitPoints (byRank A s) ∧
      typeLT (byRank A s) = (Order.cof (Iio δ)).ord := by
  have ex (a : Iio i) : ∃ x : s, typein LT.lt x = typein LT.lt a :=
    typein_surj _ ((typein_lt_type _ a).trans_eq he.symm)
  choose f hf using ex
  have hm : StrictMono f := by
    intro a b l
    rw [← typein_lt_typein LT.lt,hf,hf,typein_lt_typein]
    exact l
  have sur (x : s) : ∃ a, f a = x := by
    obtain ⟨a,h⟩ := typein_surj _ ((typein_lt_type _ x).trans_eq he)
    exact ⟨a,typein_injective _ ((hf a).trans h)⟩
  let g (a : Iio i) : Iio δ := ⟨(f a).val,hs (f a).property⟩
  have hg : StrictMono g := fun _ _ l => hm l
  have hit (x) (hx : x < δ) : ∃ a ∈ A, x < (g a).val := by
    obtain ⟨y,hy,l,_⟩ := hl.2 x hx
    obtain ⟨a,h⟩ := sur ⟨y,hy⟩
    obtain ⟨b,hb,e⟩ := ha a
    have hy' : x < (f a).val := by rw [h]; exact l
    exact ⟨b,hb,hy'.trans_le (show (f a).val ≤ (f b).val from hm.monotone e)⟩
  have co : IsCofinal (range g) := by
    intro x
    obtain ⟨b,_,hb⟩ := hit x.val x.property
    exact ⟨g b,mem_range_self _,hb.le⟩
  have mem (a) (h : a ∈ A) : (f a).val ∈ byRank A s :=
    ⟨(f a).property,a,h,(rank_prefix _).symm.trans (hf a)⟩
  refine ⟨⟨hl.1,fun x hx => ?_⟩,?_⟩
  · obtain ⟨a,h,l⟩ := hit x hx
    exact ⟨_,mem a h,l,hs (f a).property⟩
  · rw [← Order.cof_congr_of_strictMono hg co,← ho]
    let e (a : A) : byRank A s := ⟨_,mem a.val a.property⟩
    have mono : StrictMono e := fun _ _ l => hm l
    have onto : Function.Surjective e := by
      rintro ⟨x,hx,a,ha',eq⟩
      have h : f a = ⟨x,hx⟩ := typein_injective _
        ((hf a).trans (eq.symm.trans (rank_prefix ⟨x,hx⟩).symm))
      exact ⟨⟨a,ha'⟩,Subtype.ext (congrArg (fun x : s => x.val) h)⟩
    symm
    exact type_eq.mpr ⟨⟨Equiv.ofBijective e ⟨mono.injective,onto⟩,mono.lt_iff_lt⟩⟩

variable [Infinite X] [NoMaxOrder X]

/-- Simultaneous earlier codes for all members of each small family. -/
theorem code_cuts (hc : ℵ₀ < Order.cof X) (hi : ∀ x : X, #(Iic x) < Order.cof X)
    (C : X → Set X) (hw : ∀ x, #(ClubCuts C x) < Order.cof X) :
    ∃ B : X → Set X, (∀ x, BddAbove (B x)) ∧ ∃ D, IsClub D ∧
      ∀ δ ∈ D, ∀ y < δ, ∀ s ∈ ClubCuts C y, ∃ t < δ, B t = s := by
  classical
  obtain ⟨p⟩ := Cardinal.eq.mp (show #(X × X) = #X from
    by rw [mk_prod,Cardinal.lift_id,Cardinal.mul_eq_self (aleph0_le_mk X)])
  have emb (y : X) : Nonempty (ClubCuts C y ↪ X) :=
    (hw y).le.trans (Order.cof_le_cardinalMk _)
  let e (y) := Classical.choice (emb y)
  let R (u : X × X) := if h : ∃ s, e u.1 s = u.2 then h.choose.val else ∅
  let B (x : X) := R (p.symm x)
  have bound (x) : BddAbove (B x) := by
    refine ⟨(p.symm x).1,?_⟩
    unfold B R
    split
    next h =>
      obtain ⟨z,_,_,eq⟩ := h.choose.property
      rw [eq]
      exact fun _ hx => le_of_lt hx.2
    next => simp
  choose up hup using fun x : X => exists_gt x
  let D (y : X) := ⋂ s : ClubCuts C y, Ici (up (p (y,e y s)))
  have hd (y) : IsClub (D y) :=
    IsClub.iInter hc.ne' (by simpa using hw y) fun _ => PcfProject.isClub_Ici _
  have diag := PcfProject.diagonalClubHypothesis_of_small_initial_segments hc.ne'
    (alpha := X) (fun x => by simpa using hi x)
  refine ⟨B,bound,_,diag D hd,?_⟩
  intro δ hδ y l s hs
  let a : ClubCuts C y := ⟨s,hs⟩
  refine ⟨p (y,e y a),(hup _).trans_le (mem_iInter.mp (show δ ∈ D y from hδ y l) a),?_⟩
  unfold B
  rw [Equiv.symm_apply_apply]
  unfold R
  split
  next h => exact congrArg Subtype.val ((e y).injective h.choose_spec)
  next h => exact (h ⟨a,rfl⟩).elim

theorem approachability_of_thin {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) (hcf : κ < Order.cof X)
    (hi : ∀ x : X, #(Iic x) < Order.cof X) {C : X → Set X}
    (hc : ∀ δ ∈ PcfProject.StrictLimitPoints univ,
      ClubBelow (C δ) δ ∧ typeLT (C δ) ≤ κ.ord) (hw : ∀ x, #(ClubCuts C x) ≤ κ) :
    Approachability X := by
  have hn := hk.trans_lt hcf
  obtain ⟨B,hb,D,hd,he⟩ := code_cuts hn hi C (fun x => (hw x).trans_lt hcf)
  let o := Order.succ κ.ord
  have small : #o.ToType < Order.cof X := by
    unfold o
    rw [mk_toType,Order.succ_eq_add_one,card_add_one,card_ord,Cardinal.add_one_eq hk]
    exact hcf
  let L := PcfProject.StrictLimitPoints (univ : Set X)
  let S (i : o.ToType) := {δ ∈ L | typeLT (C δ) = typein LT.lt i}
  have good (i) : ApproachabilitySmall (S i) := by
    obtain ⟨A,ha,ho⟩ := exists_ord_cof_eq (Iio i)
    refine ⟨fun x => byRank A (B x),fun x => (hb x).mono (fun _ e => e.1),D,hd,?_⟩
    rintro δ hδ ⟨hl,eq⟩
    have e : typeLT (C δ) = typeLT (Iio i) := eq.trans (type_Iio_lt i).symm
    obtain ⟨sub,lim,_⟩ := (hc δ hl).1
    obtain ⟨acc,ht⟩ := thin_byRank sub lim e ha ho
    refine ⟨byRank A (C δ),fun _ h => sub h.1,acc,ht,fun y l => ?_⟩
    obtain ⟨t,hlt,r⟩ := he δ hδ y l _ ⟨δ,hl,l.le,rfl⟩
    exact ⟨t,hlt,(congrArg (byRank A) r).trans (byRank_cut A _ _)⟩
  obtain ⟨A,ha,E,hE,hit⟩ := approachability_union hn hi small S good
  have hL : IsClub L := PcfProject.strictLimitPoints_isClub hn.ne'
    (show IsCofinal (univ : Set X) from fun x => ⟨x,mem_univ _,le_rfl⟩)
  refine ⟨A,ha,_,hE.inter hn.ne' hL,?_⟩
  rintro δ ⟨hδ,hl⟩
  have lt : typeLT (C δ) < typeLT o.ToType := by
    rw [type_toType]
    exact (hc δ hl).2.trans_lt (Order.lt_succ _)
  obtain ⟨i,h⟩ := typein_surj _ lt
  exact hit δ hδ (mem_iUnion.mpr ⟨i,hl,h.symm⟩)

end PCF

theorem WeakSquare.approachability {κ : Cardinal.{u}} (hw : WeakSquare κ) (hk : ℵ₀ ≤ κ) :
    PCF.Approachability (Order.succ κ).ord.ToType := by
  obtain ⟨C,hc,_,ht⟩ := (weakSquare_iff_cuts hk).mp hw
  letI := Cardinal.noMaxOrder (hk.trans (Order.lt_succ κ).le)
  letI : Infinite (Order.succ κ).ord.ToType := Cardinal.infinite_iff.mpr (by
    rw [mk_ord_toType]; exact hk.trans (Order.lt_succ _).le)
  have hcf : κ < Order.cof (Order.succ κ).ord.ToType := by
    rw [cof_toType,(isRegular_succ hk).cof_ord]
    exact Order.lt_succ _
  exact PCF.approachability_of_thin hk hcf (fun x => by
    simpa using PcfProject.smallInitialSegments_ord_toType_of_isRegular (isRegular_succ hk) x) hc ht

theorem JensenSquare.approachability {κ : Cardinal.{u}} (h : JensenSquare κ) (hk : ℵ₀ ≤ κ) :
    PCF.Approachability (Order.succ κ).ord.ToType :=
  (h.weak hk).approachability hk

end InfinitaryCombinatorics
