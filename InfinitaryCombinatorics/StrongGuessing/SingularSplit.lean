import InfinitaryCombinatorics.StrongGuessing.RankGaps
import InfinitaryCombinatorics.StrongGuessing.Reservoir

/-! # A coherent partition at a singular predecessor

For a desired length δ, work at a regular cofinality above both
cf κ and |δ| but below κ. The old row is small and its sparse
marks are bounded. Constant order type on a stationary set fixes
the label. Each label obtained this way lies above its request.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


variable {B : Height κ → Set (Height κ)} {P : Set (Index κ)}

theorem singular_reservoir (hk : ℵ₀ ≤ κ) (c : SquareRows κ B)
    {S : Set (Height κ)} {δ : Ordinal.{u}} {μ : Cardinal.{u}}
    (big : max (max ℵ₀ κ.ord.cof) δ.card < μ)
    (st : InfinitaryCombinatorics.Stationary (S ∩ CofinalityPoints (Height κ) μ)) :
    Reservoir κ B S δ := by
  let _a := Cardinal.noMaxOrder (hk.trans (Order.le_succ _))
  let _b := height_nonempty hk
  intro E d
  obtain ⟨z,⟨m,l,cf⟩,a⟩ := st _ (strictLimitPoints_isClub (height_unc hk) d.isCofinal)
  obtain ⟨t,u⟩ := max_lt_iff.mp (big.trans_eq cf.symm)
  obtain ⟨unc,k⟩ := max_lt_iff.mp t
  have small := c.small_of_cof l k
  exact ⟨z,m,l,small,acc_inter (c.clubs.1 z l) unc a d,
    (mk_le_mk_of_subset inter_subset_left).trans_lt small,.inr ⟨k,u⟩⟩

theorem singular_piece [Nonempty P] (hk : ℵ₀ < κ) (sg : κ.IsSingular)
    (c : SquareRows κ B) (co : IsCofinal P) (size : #P = κ.ord.cof) (i : P) :
    ∃ j : P, i < j ∧ Reservoir κ (trim B (sparse P B))
      {z | stamp P B z = j} (typein LT.lt i.val) := by
  let _a := Cardinal.noMaxOrder (hk.le.trans (Order.le_succ _))
  let _b := height_nonempty hk.le
  let δ := typein LT.lt i.val
  let χ := max (max ℵ₀ κ.ord.cof) δ.card
  let μ := Order.succ χ
  have upper : μ < κ := sg.isSuccLimit.succ_lt
    (max_lt (max_lt hk sg.cof_ord_lt) (lt_ord.mp (index_lt i.val)))
  have reg : μ.IsRegular := isRegular_succ ((le_max_left _ _).trans (le_max_left _ _))
  have st := cofinalityPoints_stationary reg (isRegular_succ hk.le)
    (upper.trans (Order.lt_succ _))
  obtain ⟨T,sub,t,_,_,eq⟩ := c.clubs.thin hk.le (height_large hk.le) c.short st
  have high (z) (m : z ∈ T) : χ < Order.cof (Iio z) :=
    (Order.lt_succ χ).trans_eq (sub m).2.symm
  have k (z) (m : z ∈ T) := (le_max_right ℵ₀ κ.ord.cof).trans_lt
    ((le_max_left _ δ.card).trans_lt (high z m))
  have same (z) (m : z ∈ T) : stamp P B z = missing P (visible P B z) := by
    rw [stamp,ite_eq_right
      (sparse_bounded P c.clubs (sub m).1 (size.trans_lt (k z m)))]
  obtain ⟨z,m,_⟩ := t _ IsClub.univ
  let j := stamp P B z
  have lt : i < j := by
    have r := c.clubs.1 z (sub m).1
    have l : δ < (Order.cof (Iio z)).ord :=
      lt_ord.mpr ((le_max_right _ _).trans_lt (high z m))
    have u := missing_above P co (c.small_of_cof (sub m).1 (k z m))
    rw [← same z m] at u
    change i.val < j.val
    exact (typein_lt_typein LT.lt).mp
      (l.trans_le ((PCF.row_type_lower r.1 r.2.1).trans u))
  have rows := (rankMarks_coherent c.clubs (typein LT.lt '' P)).square c
  refine ⟨j,lt,singular_reservoir hk.le rows (Order.lt_succ χ) ?_⟩
  apply t.mono
  intro y n
  refine ⟨?_,sub n⟩
  change stamp P B y = stamp P B z
  have vis : visible P B y = visible P B z := by
    unfold visible
    exact congrArg (fun θ => {p : P | typein LT.lt p.val < θ}) (eq y n z m)
  rw [same y n,same z m,vis]

theorem singular_split (hk : ℵ₀ < κ) (sg : κ.IsSingular) (c : SquareRows κ B) :
    SplitSquare κ (Height κ) := by
  let _a := Cardinal.noMaxOrder hk.le
  let _b := index_nonempty hk.le
  obtain ⟨P,co,len⟩ := exists_ord_cof_eq (Index κ)
  have size : #P = κ.ord.cof :=
    ((congrArg Ordinal.card len).trans (card_ord _)).trans (cof_toType _)
  let _p : Nonempty P := by
    obtain ⟨x,h,_⟩ := co (Classical.arbitrary _)
    exact ⟨⟨x,h⟩⟩
  choose f h r using singular_piece hk sg c co size
  let b (j : P) := typein LT.lt (Function.invFun f j).val
  have rows := (rankMarks_coherent c.clubs (typein LT.lt '' P)).square c
  refine SplitSquare.of_reservoir hk.le b rows (stamp_stable P c.clubs) ?_
  intro θ lt
  obtain ⟨j,k⟩ := cofinal_choices P co len f h _ lt
  refine ⟨f j,k,?_⟩
  have u := r (Function.invFun f (f j))
  rw [Function.invFun_eq (f := f) ⟨j,rfl⟩] at u
  exact u


end InfinitaryCombinatorics.StrongGuessing
