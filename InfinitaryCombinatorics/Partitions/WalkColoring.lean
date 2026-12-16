import InfinitaryCombinatorics.Partitions.BracketPairs
import InfinitaryCombinatorics.Principles.WalkStationary
import InfinitaryCombinatorics.Principles.ClubGuessing

/-! Strong square-bracket colouring at the successor of a regular cardinal.
Use short cofinal rows, recover a common target of two walks and read its
stationary cell. No coherence or bound on the number of different rows
is needed. Compare the proof by Shelah in Caicedo, 580,
partition notes IV, Theorem 5. Here the target is read from matching
finite lower traces, using two successive stationary thinnings. -/
namespace InfinitaryCombinatorics
open Set Cardinal Ordinal PCF
universe u
variable {κ : Cardinal.{u}} {X : Type u} [LinearOrder X] [WellFoundedLT X]

namespace WalkRows

/-- Choose a cofinal row of minimum order type at every level. -/
theorem short_rows (bound : ∀ z : X, #(Iio z) ≤ κ) :
    ∃ W : WalkRows X, ∀ z, typeLT (W.C z) ≤ κ.ord := by
  have row (z : X) : ∃ C : Set X, C ⊆ Iio z ∧
      (∀ i < z, ∃ t ∈ C, i ≤ t) ∧ typeLT C ≤ κ.ord := by
    obtain ⟨S,hs,ho⟩ := Ordinal.exists_ord_cof_eq (Iio z)
    let f : S → X := fun x => x.val.val
    have hf : StrictMono f := fun _ _ h => h
    refine ⟨range f,forall_mem_range.mpr (fun i => i.val.property),?_,
      ((hf.orderIso f).toRelIsoLT.ordinalType_congr.symm.trans ho).trans_le
        (ord_le_ord.mpr ((Order.cof_le_cardinalMk _).trans (bound z)))⟩
    intro i hi
    obtain ⟨t,ht,hle⟩ := hs ⟨i,hi⟩
    exact ⟨_,mem_range_self (⟨t,ht⟩ : S),hle⟩
  choose C sub cof short using row
  exact ⟨⟨C,sub,fun {i z} h => cof z i h⟩,short⟩

theorem stable_of_short (W : WalkRows X) (short : ∀ z, typeLT (W.C z) ≤ κ.ord)
    {d : X} (hd : d ∈ CofinalityPoints X κ) (z : X) : W.Stable d d z := by
  intro t ht
  have h := (W.upper_bounds ht).1
  let s : W.C t := ⟨W.step h,(W.step_mem h).1⟩
  have sm : #(Iio s) < κ := lt_ord.mp ((typein_lt_type LT.lt s).trans_le (short t))
  refine lt_of_le_of_ne (W.cutSup_le _ _) fun eq => ?_
  have acc := (W.cutSup_eq_target hd.1.1 t).mp eq
  let f (a : Iio s) : Iio d := ⟨a.val.val,lt_of_not_ge fun ha =>
    (show a.val.val < W.step h from a.property).not_ge (W.step_le h a.val.property ha)⟩
  have cof : IsCofinal (range f) := by
    intro i
    obtain ⟨y,hy,iy,yd⟩ := acc.2 i i.property
    let a : Iio s := ⟨⟨y,hy⟩,yd.trans_le (W.step_mem h).2⟩
    exact ⟨_,mem_range_self a,iy.le⟩
  exact sm.not_ge (hd.2.ge.trans ((Order.cof_le cof).trans mk_range_le))

end WalkRows

/-- A single colouring sees every colour on each cofinal set. -/
theorem walkColoring_successor (hk : κ.IsRegular) :
    ∃ c : PairColoring (Point (Order.succ κ)) (Point (Order.succ κ)),
      ∀ A, IsCofinal A → c.colorsOn A = Set.univ := by
  classical
  let X := Point (Order.succ κ)
  have hr := isRegular_succ hk.aleph0_le
  let := point_nonempty hr
  let := Cardinal.noMaxOrder hr.aleph0_le
  have cf : Order.cof X = Order.succ κ := (cof_toType _).trans hr.cof_ord
  have hc := (hk.aleph0_le.trans_lt (Order.lt_succ κ)).trans_eq cf.symm
  have small (d : X) : #(Iic d) < Order.cof X := by
    obtain ⟨t,lt⟩ := exists_gt d
    exact ((mk_le_mk_of_subset (show Iic d ⊆ Iio t from
      fun _ h => lt_of_le_of_lt h lt)).trans_lt (initial_small t)).trans_eq cf.symm
  obtain ⟨W,short⟩ := WalkRows.short_rows (κ := κ) (X := X)
    (fun z => Order.lt_succ_iff.mp (initial_small z))
  have stat := cofinalityPoints_stationary hk hr (Order.lt_succ _)
  obtain ⟨p,hp,disj,cover⟩ := Stationary.split_successor hk.aleph0_le (type_toType _) stat
  let label (d : X) := if h : ∃ i, d ∈ p i then h.choose else d
  refine ⟨PairColoring.ofLT (fun x z _ => label (W.recover x z)) (Classical.arbitrary X),?_⟩
  intro A ha
  apply eq_univ_of_forall
  intro i
  have sub (d) (m : d ∈ p i) : d ∈ CofinalityPoints X κ :=
    cover ▸ mem_iUnion.mpr ⟨i,m⟩
  obtain ⟨x,hx,z,hz,xz,hit⟩ := W.recover_hits hc small ha (hp i)
    (fun d m => (sub d m).1.1) (fun d m z _ => W.stable_of_short short (sub d m) z)
  refine PairColoring.mem_colorsOn_iff_lt.mpr ⟨x,hx,z,hz,xz,?_⟩
  have e : ∃ j, W.recover x z ∈ p j := ⟨i,hit⟩
  have same : e.choose = i := by
    by_contra ne
    exact Set.disjoint_left.mp (disj ne) e.choose_spec hit
  simp only [PairColoring.ofLT,dite_eq_left xz,label,dite_eq_left e,same]

theorem not_bracketArrow_successor (hk : κ.IsRegular) :
    ¬ BracketArrow (Order.succ κ) (Order.succ κ) (Order.succ κ) := by
  rw [bracketArrow_iff (mk_ord_toType _) (mk_ord_toType _),not_pairBracket_iff]
  obtain ⟨c,h⟩ := walkColoring_successor hk
  refine ⟨c,fun A size i => ?_⟩
  have cof : IsCofinal A := by
    by_contra no
    obtain ⟨x,hx⟩ := not_isCofinal_iff.mp no
    exact (initial_small x).not_ge (size.ge.trans (mk_le_mk_of_subset (fun y hy => hx y hy)))
  exact show i ∈ c.colorsOn A by rw [h A cof]; trivial

theorem not_bracketArrow_successor_le (hk : κ.IsRegular) {θ : Cardinal.{u}}
    (pos : 0 < θ) (size : θ ≤ Order.succ κ) :
    ¬ BracketArrow (Order.succ κ) (Order.succ κ) θ := by
  let : Nonempty θ.out := mk_ne_zero_iff.mp (by rw [mk_out]; exact pos.ne')
  obtain ⟨e⟩ := (show #θ.out ≤ #(Order.succ κ).out by rwa [mk_out,mk_out])
  intro h
  exact not_bracketArrow_successor hk (PairBracket.more_colors h
    (f := Function.invFun e) (fun x => ⟨e x,Function.leftInverse_invFun e.injective x⟩))

end InfinitaryCombinatorics
