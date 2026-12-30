import InfinitaryCombinatorics.Principles.ShelahGuessing.LocalEquiv
import InfinitaryCombinatorics.Foundations.Representatives
import InfinitaryCombinatorics.PCF.ClubGuess

/-!
# Reading an ordinary meeting family from local guessing

Give each position a fresh copy of all χ labels above it. Choose one
point of cofinality ℵ₁, closed under the coding, on the guessing club.
The tables before this single point suffice for every test of size ℵ₁
in χ. Lifting the labels of a test to cofinal positions and thinning
in the ambient order preserves distinctness of the labels.
-/

namespace InfinitaryCombinatorics.ShelahGuessing
open Set Cardinal Ordinal
universe u
variable {χ : Cardinal.{u}}

theorem CofinalIn.thin_to_cof {X : Type u} [LinearOrder X] [WellFoundedLT X]
    {w : Set X} {γ : X} (h : CofinalIn w γ) :
    ∃ V ⊆ w, CofinalIn V γ ∧ typeLT V = (Order.cof (Iio γ)).ord := by
  obtain ⟨A,co,ot⟩ := exists_ord_cof_eq w
  let g : A → X := fun i => i.val.val
  have mono : StrictMono g := fun _ _ lt => lt
  have sub : range g ⊆ w := range_subset_iff.mpr (fun i => i.val.property)
  rw [← cof_of_trace h.1 h.2] at ot
  refine ⟨range g,sub,⟨sub.trans h.1,h.2.1,?_⟩,
    (mono.orderIso g).toRelIsoLT.ordinalType_congr.symm.trans ot⟩
  intro x hx
  obtain ⟨y,hy,lt,_⟩ := h.2.2 x hx
  obtain ⟨z,hz,le⟩ := co ⟨y,hy⟩
  exact ⟨_,mem_range_self (⟨z,hz⟩ : A),lt.trans_le le,h.1 z.property⟩

/-- A fixed club of levels on which every previous position has a full
copy of the labels, with distinct codes across all positions. -/
private theorem level_codes (inf : ℵ₀ ≤ χ) :
    ∃ (code : Level χ × Point χ → Level χ) (B : Set (Level χ)),
      Function.Injective code ∧ IsClub B ∧
      ∀ γ ∈ B, ∀ x < γ, ∀ y, x ≤ code (x,y) ∧ code (x,y) < γ := by
  have reg := isRegular_succ inf
  have hu := inf.trans_lt (Order.lt_succ χ)
  have cf : Order.cof (Level χ) = Order.succ χ := (cof_toType _).trans reg.cof_ord
  have size : #(Level χ × Point χ) ≤ Order.succ χ := by
    simp only [mk_prod,Cardinal.lift_id,mk_ord_toType]
    exact mul_le_of_le hu.le le_rfl (Order.le_succ _)
  have space (r : Level χ × Point χ) : #(Level χ × Point χ) ≤ #(Ici r.1) := by
    have co : IsCofinal (Ici r.1) := fun t => ⟨max r.1 t,mem_Ici.mpr (le_max_left r.1 t),le_max_right r.1 t⟩
    exact size.trans (cf.ge.trans (Order.cof_le co))
  obtain ⟨code,inj,above⟩ := distinct_representatives (fun r : Level χ × Point χ => Ici r.1) space
  obtain ⟨B,club,close⟩ := closure_club reg hu (fun x => range (fun y => code (x,y)))
    (fun _ => mk_range_le.trans_lt ((mk_ord_toType χ).trans_lt (Order.lt_succ _)))
  exact ⟨code,B,inj,club,fun γ m x lt y => ⟨above (x,y),close γ m x lt (mem_range_self y)⟩⟩

/-- No bound on powers of χ or on the continuum is needed. -/
theorem G.meeting (hg : G χ) (big : ℵ₁ ≤ χ) : H ℵ₁ χ := by
  have inf := aleph0_lt_aleph_one.le.trans big
  obtain ⟨D,C,card,club,hit⟩ := hg
  obtain ⟨code,B,inj,closed,inside⟩ := level_codes inf
  have both := club.inter (level_cof inf) closed
  obtain ⟨γ,cf,acc⟩ := PCF.club_cof_point isRegular_aleph_one (isRegular_succ inf)
    (big.trans_lt (Order.lt_succ χ)) both
  have mem := PcfProject.strictLimitPoints_subset_of_dirSupClosed both.dirSupClosed acc
  obtain ⟨A,co,ot⟩ := exists_ord_cof_eq (Iio γ)
  rw [cf] at ot
  let F (i : Iio γ) := Prod.snd '' (code ⁻¹' D i.val)
  have small (i : Iio γ) : #(F i) ≤ ℵ₀ :=
    mk_image_le.trans ((mk_preimage_of_injective code _ inj).trans_eq (card i.val))
  refine ⟨{t ∈ range F | #t = ℵ₀},(mk_le_mk_of_subset (sep_subset _ _)).trans
    (mk_range_le.trans (level_size γ)),fun _ h => h.2,?_⟩
  intro X hX
  obtain ⟨e⟩ : Nonempty (A ↪ X) := (size_of_type ot).le.trans_eq hX.symm
  let label (i : A) := (e i).val
  have unique : Function.Injective label := Subtype.val_injective.comp e.injective
  let f (i : A) := code (i.val.val,label i)
  have bound (i : A) : i.val.val ≤ f i ∧ f i < γ :=
    inside γ mem.2 i.val.val i.val.property (label i)
  have live : CofinalIn (range f) γ := by
    apply (cofinalIn_iff (aleph0_lt_aleph_one.le.trans_eq cf.symm)).mpr
    refine ⟨range_subset_iff.mpr (fun i => (bound i).2),fun x => ?_⟩
    obtain ⟨y,hy,le⟩ := co x
    let a : A := ⟨y,hy⟩
    exact ⟨⟨f a,(bound a).2⟩,mem_range_self a,(show x.val ≤ y.val from le).trans (bound a).1⟩
  obtain ⟨w,sub,cof,shape⟩ := live.thin_to_cof
  rw [cf] at shape
  obtain ⟨j,hj,eq⟩ := hit γ mem.1 cf w cof shape
  let i : Iio γ := ⟨j,hj⟩
  let U := f ⁻¹' D j
  have into : D j ∩ w ⊆ f '' U := by
    rintro z ⟨hz,m⟩
    obtain ⟨a,rfl⟩ := sub m
    exact ⟨a,hz,rfl⟩
  have many : ℵ₀ ≤ #U := eq.ge.trans ((mk_le_mk_of_subset into).trans mk_image_le)
  have decode : label '' U ⊆ F i ∩ X := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨⟨(a.val.val,label a),ha,rfl⟩,(e a).property⟩
  have lo := (many.trans_eq (mk_image_eq unique).symm).trans (mk_le_mk_of_subset decode)
  have le : #(F i ∩ X : Set (Point χ)) ≤ #(F i) := mk_le_mk_of_subset inter_subset_left
  exact ⟨F i,⟨mem_range_self i,le_antisymm (small i) (lo.trans le)⟩,
    le_antisymm (le.trans (small i)) lo⟩

theorem g_iff_pr_of_aleph_one_le (big : ℵ₁ ≤ χ) :
    G χ ↔ Pr (Order.succ χ) ℵ₁ :=
  ⟨fun h => h.pr big (h.meeting big),Pr.to_G⟩

theorem Pr.meeting (h : Pr (Order.succ χ) ℵ₁) : H ℵ₁ χ := by
  have big : ℵ₁ ≤ χ := Order.lt_succ_iff.mp h.2.1
  exact h.to_G.meeting big

end InfinitaryCombinatorics.ShelahGuessing
