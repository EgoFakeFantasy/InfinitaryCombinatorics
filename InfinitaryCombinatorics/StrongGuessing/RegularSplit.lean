import InfinitaryCombinatorics.StrongGuessing.RankCuts
import InfinitaryCombinatorics.StrongGuessing.Reservoir

/-! # A coherent partition at a regular predecessor

At cofinality κ, pressing down on a square club member and
thinning its rank produces a single rank with unboundedly many
stationary fibers. Remove that member and the part preceding it.
The marker survives on every proper trace. A proper accumulation
point of a long intersection supplies each requested length below κ.
-/

noncomputable section
namespace InfinitaryCombinatorics.StrongGuessing
open Set Cardinal Ordinal PcfProject
universe u
variable {X : Type u} [LinearOrder X] [WellFoundedLT X] {κ : Cardinal.{u}}
variable {C A : X → Set X} {s t : Set X} {x y z : X}


variable {B : Height κ → Set (Height κ)}

def frequent (B : Height κ → Set (Height κ)) (i : Index κ) :=
  {x | InfinitaryCombinatorics.Stationary
    {z ∈ CofinalityPoints (Height κ) κ | rankMarks B {typein LT.lt i} z = {x}}}

theorem frequent_above (reg : κ.IsRegular) (c : SquareRows κ B) (v : Height κ) :
    ∃ i : Index κ, ∃ x ∈ frequent B i, v < x := by
  classical
  have hk := reg.aleph0_le
  let _a := Cardinal.noMaxOrder (hk.trans (Order.le_succ _))
  let _b := index_nonempty hk
  obtain ⟨w,vw⟩ := exists_gt v
  let S := CofinalityPoints (Height κ) κ ∩ Ici w
  have st : InfinitaryCombinatorics.Stationary S :=
    (cofinalityPoints_stationary reg (isRegular_succ hk) (Order.lt_succ _)).inter_club
      (PcfProject.isClub_Ici w) (height_unc hk)
  have pick (z) : ∃ x : Height κ, ∃ i : Index κ,
      z ∈ S → v < x ∧ x < z ∧ rankMarks B {typein LT.lt i} z = {x} := by
    by_cases m : z ∈ S
    · obtain ⟨x,n,l,k⟩ := (c.clubs.1 z m.1.1).2.1.2 _ (vw.trans_le m.2)
      obtain ⟨i,e⟩ := index_of_lt ((position_lt n).trans_le (c.short _ m.1.1))
      exact ⟨x,i,fun _ => ⟨l,k,single_eq n e.symm⟩⟩
    exact ⟨v,Classical.arbitrary _,fun n => (m n).elim⟩
  choose f g h using pick
  have small (x : Height κ) : #(Iic x) < Order.cof (Height κ) := by
    simpa using smallInitialSegments_ord_toType_of_isRegular (isRegular_succ hk) x
  obtain ⟨x,t⟩ := InfinitaryCombinatorics.Stationary.press_down (height_unc hk) small st
    (f := f) (fun z m => (h z m).2.1)
  obtain ⟨i,r⟩ := InfinitaryCombinatorics.Stationary.stationary_fiber (height_unc hk) t g
    ((index_card κ).trans_lt (height_large hk))
  obtain ⟨z,m,_⟩ := r _ IsClub.univ
  refine ⟨i,x,?_,((h z m.1.1).1.trans_eq m.1.2)⟩
  apply r.mono
  intro y n
  refine ⟨n.1.1.1,?_⟩
  rw [← n.2,← n.1.2]
  exact (h y n.1.1).2.2

theorem frequent_rank (reg : κ.IsRegular) (c : SquareRows κ B) :
    ∃ i : Index κ, IsCofinal (frequent B i) := by
  by_contra! no
  have bnd (i : Index κ) : ∃ v, ∀ x ∈ frequent B i, x < v := by
    by_contra! h
    exact no i (fun v => h v)
  choose f hf using bnd
  obtain ⟨v,h⟩ := PCF.strict_bound (isRegular_succ reg.aleph0_le)
    ((index_card κ).trans_lt (Order.lt_succ _)) f
  obtain ⟨i,x,m,l⟩ := frequent_above reg c v
  exact l.not_ge ((hf _ _ m).trans (h i)).le

theorem regular_reservoir (reg : κ.IsRegular) (unc : ℵ₀ < κ)
    (c : SquareRows κ B) {I : Type u} {e : Height κ → I} (stable : Stable B e)
    {i : I} (h : InfinitaryCombinatorics.Stationary {z ∈ CofinalityPoints (Height κ) κ | e z = i})
    {δ : Ordinal.{u}} (lt : δ < κ.ord) : Reservoir κ B {z | e z = i} δ := by
  let _a := Cardinal.noMaxOrder (unc.le.trans (Order.le_succ _))
  let _b := height_nonempty unc.le
  intro E d
  obtain ⟨z,⟨⟨l,cf⟩,m⟩,a⟩ := h _
    (strictLimitPoints_isClub (height_unc unc.le) d.isCofinal)
  have r := c.clubs.1 z l
  have big := unc.trans_eq cf.symm
  have co := acc_inter r big a d
  have sub : B z ∩ E ⊆ Iio z := inter_subset_left.trans r.1
  have le := PCF.row_type_lower sub co
  rw [cf] at le
  obtain ⟨x,n,k⟩ := position_surj (lt.trans_le le)
  obtain ⟨y,yz,xy,p⟩ := acc_above big co (sub n)
  have old := strictLimitPoints_mono inter_subset_left p
  have small : #(B y) < κ := lt_ord.mp ((c.clubs.drop l yz old).trans_le (c.short z l))
  have row : B y ∩ E = (B z ∩ E) ∩ Iio y := by
    rw [c.clubs.2 z l y yz old,inter_right_comm]
  refine ⟨y,(stable _ l _ yz old).trans m,strictLimitPoints_mono (subset_univ _) old,small,
    ?_,(mk_le_mk_of_subset inter_subset_left).trans_lt small,.inl ⟨reg,?_⟩⟩
  · rw [row]
    exact (acc_cut _ le_rfl).mpr p
  exact k.ge.trans (type_mono (show (B z ∩ E) ∩ Iio x ⊆ B y ∩ E by
    rw [row]; exact inter_subset_inter_right _ (Iio_subset_Iio xy.le)))

theorem regular_split (reg : κ.IsRegular) (unc : ℵ₀ < κ) (c : SquareRows κ B) :
    SplitSquare κ (Height κ) := by
  let _ne := index_nonempty reg.aleph0_le
  obtain ⟨i,co⟩ := frequent_rank reg c
  have le : #(Index κ) ≤ #(frequent B i) :=
    (index_card κ).le.trans ((height_large unc.le).le.trans (Order.cof_le co))
  obtain ⟨f⟩ := le
  let a (j : Index κ) : Set (Height κ) := {(f j).val}
  have hi : Function.Injective a := by
    intro x y eq
    exact f.injective (Subtype.ext (singleton_eq_singleton_iff.mp eq))
  let b (s : Set (Height κ)) := typein LT.lt (Function.invFun a s)
  have rows := (rankMarks_coherent c.clubs {typein LT.lt i}).square c
  have st := single_stable c.clubs (typein LT.lt i)
  refine SplitSquare.of_reservoir unc.le b rows st ?_
  intro θ lt
  obtain ⟨j,hj⟩ := index_of_lt lt
  have eq : b (a j) = θ := by
    rw [show b (a j) = typein LT.lt (Function.invFun a (a j)) from rfl,
      Function.leftInverse_invFun hi j,hj]
  refine ⟨a j,eq.ge,?_⟩
  exact regular_reservoir reg unc rows st (f j).property (eq.trans_lt lt)


end InfinitaryCombinatorics.StrongGuessing
