import InfinitaryCombinatorics.Principles.DiamondColumns
import InfinitaryCombinatorics.Principles.PartitionedClubGuessing

/-!
# Guessing a full club and an arbitrary subset in each cell

A single system works for every choice of cell, club and subset.
Diamond supplies the club guess even at the immediate successor.
-/
namespace InfinitaryCombinatorics
open Set Cardinal Ordinal PCF
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ τ : Cardinal.{u}}
  {S : Set X} {p C d : X → Set X}

structure DiamondClubGuessing (S : Set X) (κ : Cardinal.{u}) (p C d : X → Set X) : Prop
    extends PartitionedClubGuessing S κ p C where
  initial : ∀ δ, d δ ⊆ Iio δ
  joint : ∀ i E, IsClub E → ∀ A : Set X,
    Stationary {δ ∈ p i | C δ ⊆ E ∧ d δ = A ∩ Iio δ}

theorem DiamondClubGuessing.diamond (h : DiamondClubGuessing S κ p C d) (i : X) :
    DiamondOn (p i) :=
  ⟨d,h.initial,fun A => (h.joint i univ IsClub.univ A).mono fun _ e => ⟨e.1,e.2.2⟩⟩

/-- If the proposed row is cofinal, thin it respecting *all* closed
targets. Otherwise use an arbitrary club of minimal order type. -/
private theorem thin_row {δ : X} (hk : ℵ₀ ≤ κ) (hδ : δ ∈ CofinalityPoints X κ)
    (H : Set X) (sub : H ⊆ Iio δ) :
    ∃ D, ClubBelow D δ ∧ typeLT D = κ.ord ∧
      (δ ∈ PcfProject.StrictLimitPoints H → ∀ E, IsClub E → H ⊆ E → D ⊆ E) := by
  by_cases h : δ ∈ PcfProject.StrictLimitPoints H
  · obtain ⟨D,c,t,g⟩ := thin_club_guess hk hδ.2 sub h
    exact ⟨D,c,t,fun _ => g⟩
  have hi : δ ∈ PcfProject.StrictLimitPoints (Iio δ) := by
    refine ⟨hδ.1.1,fun x hx => ?_⟩
    obtain ⟨y,_,hy,l⟩ := hδ.1.2 x hx
    exact ⟨y,l,hy,l⟩
  obtain ⟨D,c,t,_⟩ := thin_club_guess hk hδ.2 Subset.rfl hi
  exact ⟨D,c,t,fun e => (h e).elim⟩

theorem DiamondOn.club_guessing [Infinite X] [NoMaxOrder X] (hd : DiamondOn S)
    (hc : Order.cof X ≠ ℵ₀) (small : ∀ x : X, #(Iic x) < Order.cof X)
    (hk : ℵ₀ ≤ κ) (hS : S ⊆ CofinalityPoints X κ) :
    ∃ p C d, DiamondClubGuessing S κ p C d := by
  classical
  obtain ⟨r,sub,guess⟩ := hd.columns hc small
  obtain ⟨a⟩ := (inferInstance : Nonempty X)
  obtain ⟨b,ab⟩ := exists_gt a
  obtain ⟨c,bc⟩ := exists_gt b
  let label : X → Set X := fun i => {i}
  have inj : Function.Injective label := by
    intro i j he
    have : i ∈ label j := he ▸ (show i ∈ label i from rfl)
    exact this
  let colour (δ) := Function.invFun label (r a δ)
  let p (i) := {δ ∈ S | colour δ = i}
  choose! C rows ht keeps using fun δ (hδ : δ ∈ S) =>
    thin_row hk (hS hδ) (r b δ) (sub b δ)
  have hits (i : X) (E : Set X) (hE : IsClub E) (A : Set X) :
      Stationary {δ ∈ p i | C δ ⊆ E ∧ r c δ = A ∩ Iio δ} := by
    let w := fun j => if j = a then label i else if j = b then E else A
    obtain ⟨z,hz⟩ := exists_gt (max c i)
    have acc := PcfProject.strictLimitPoints_isClub hc hE.isCofinal
    apply ((guess w).inter_club ((PcfProject.isClub_Ici z).inter hc acc) hc).mono
    rintro δ ⟨⟨hδ,eq⟩,l,hacc⟩
    have cd := ((le_max_left _ _).trans_lt hz).trans_le l
    have bd := bc.trans cd
    have mem : i ∈ Iio δ := ((le_max_right _ _).trans_lt hz).trans_le l
    have lab : r a δ = label i := by
      rw [eq a (ab.trans bd),show w a = label i from ite_eq_left rfl]
      exact inter_eq_left.mpr (singleton_subset_iff.mpr mem)
    have club : r b δ = E ∩ Iio δ := by
      rw [eq b bd]
      simp [w,ab.ne']
    refine ⟨⟨hδ,?_⟩,keeps δ hδ ?_ E hE ?_,?_⟩
    · unfold colour
      rw [lab]
      exact Function.leftInverse_invFun inj i
    · rw [club]
      refine ⟨hacc.1,fun x hx => ?_⟩
      obtain ⟨y,hy,lt,yd⟩ := hacc.2 x hx
      exact ⟨y,⟨hy,yd⟩,lt,yd⟩
    · rw [club]
      exact inter_subset_left
    · rw [eq c cd]
      simp [w,(ab.trans bc).ne',bc.ne']
  have stat (i) (E) (hE : IsClub E) : Stationary {δ ∈ p i | C δ ⊆ E} :=
    (hits i E hE ∅).mono fun _ h => ⟨h.1,h.2.1⟩
  have part : StationaryPartition S p := by
    refine ⟨fun i => (stat i univ IsClub.univ).mono fun _ h => h.1,?_,?_⟩
    · exact fun i j n => disjoint_left.mpr fun _ hi hj => n (hi.2.symm.trans hj.2)
    exact Subset.antisymm (iUnion_subset fun _ _ h => h.1)
      (fun δ h => mem_iUnion.mpr ⟨colour δ,h,rfl⟩)
  exact ⟨p,C,r c,⟨part,fun δ hδ => ⟨rows δ hδ,ht δ hδ⟩,stat⟩,sub c,hits⟩

theorem DiamondOn.club_guessing_at (ht : τ.IsRegular) (unc : ℵ₀ < τ)
    {S : Set (Point τ)} (hd : DiamondOn S) (hk : ℵ₀ ≤ κ)
    (hS : S ⊆ CofinalityPoints (Point τ) κ) :
    ∃ p C d, DiamondClubGuessing S κ p C d := by
  have : Infinite (Point τ) := aleph0_le_mk_iff.mp (unc.le.trans_eq (mk_ord_toType _).symm)
  have := Cardinal.noMaxOrder ht.aleph0_le
  exact hd.club_guessing (PcfProject.cof_ord_toType_ne_aleph0_of_isRegular_of_aleph0_lt ht unc)
    (fun x => Cardinal.lift_lt.mp
      (PcfProject.smallInitialSegments_ord_toType_of_isRegular ht x)) hk hS

end InfinitaryCombinatorics
