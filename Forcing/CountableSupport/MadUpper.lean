import MadLower
import MillerRowMarks
import YesMetaZFC.Model.Forcing.Stage.AntichainChoice
import YesMetaZFC.SetTheory.Card.Omega

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mad
open Miller

variable (M : Structure.{u}) in
set_predicate RowMember_d / rowMember_m (J j k) in M :=
  ⟪∃ i, index_sat_l(J, j, i, k)⟫

variable (M : Structure.{u}) in
set_predicate Row_d / row_m (w J j x) in M :=
  ⟪∀ k, k ∈ x ↔ k ∈ w ∧ rowMember_sat_l(J, j, k)⟫

variable (M : Structure.{u}) in
set_predicate Eligible_d / eligible_m (w J x) in M :=
  ⟪(∃ j ∈ w, row_sat_l(w, J, j, x)) ∨
    ∀ j ∈ w, ∀ y, row_sat_l(w, J, j, y) → ¬ meetsInf_sat_l(w, y, x)⟫

variable (M : Structure.{u}) in
set_predicate Refines_d / refines_m (x y) in M :=
  ⟪x ⊆ y⟫

variable {w J j x y Q : M.Domain}

include Z in
private theorem row_exists (J j : M.Domain) : ∃ x, Row_d M w J j x := by
  let η := ((Definable.nilEnv w).push J).push j
  let φ : UnarySchema 2 := { code := closedₛ rowMember_m (.bound 2) (.bound 1) .newest }
  have read k : φ.denote η k ↔ RowMember_d M J j k :=
    readₛ rowMember_sat_l M Z.1 (η.push k) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨x, hx⟩ := ZF.separation_exists_d zf φ η w
  exact ⟨x, fun k => (hx k).trans (and_congr Iff.rfl (read k))⟩

include Z in
private theorem row_infinite (hw : M.IsOmega w) (sch : Schedule M w J)
    (hj : M.mem j w) (row : Row_d M w J j x) : InfiniteReal_d M w x := by
  refine ⟨fun k hk => ((row k).mp hk).1, fun n hn => ?_⟩
  apply Classical.byContradiction
  intro no
  obtain_dep ⟨m, succ, hm⟩ := hw.1.2 n hn
  let η := ((Definable.nilEnv w).push J).push j
  let φ : BinarySchema 2 := { code := closedₛ index_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have read i k : φ.denote η i k ↔ Index_d M J j i k :=
    readₛ index_sat_l M Z.1 ((η.push i).push k) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨f, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z φ η (X := w) (Y := m) (by
    intro i hi
    obtain_dep ⟨k, hk, key⟩ := sch.1 j i hj hi
    refine ⟨k, (succ k).mpr ?_, (read i k).mpr key⟩
    rcases (hw.isOrdinal kp).wellOrder.linear.compare k hk n hn with eq | kn | nk
    · exact Or.inr eq
    · exact Or.inl kn
    · exact (no ⟨k, (row k).mpr ⟨hk, i, key⟩, nk⟩).elim)
  refine ZF.omega_not_le_finite_l pairs zf hw m hm ⟨f, fn, ?_⟩
  intro i i' k ik i'k
  exact ((sch.2 j i k ((read i k).mp (pick i k ik))).2.2 j i'
    ((read i' k).mp (pick i' k i'k))).2

include Z in
/-- An infinite fiber for each prescribed value, with disjointness
given by the unique decoding in the schedule. -/
theorem infinite_row (hw : M.IsOmega w) (sch : Schedule M w J) (hj : M.mem j w) :
    ∃ x, InfiniteReal_d M w x ∧ Row_d M w J j x := by
  obtain_dep ⟨x,r⟩ := row_exists Z (w := w) J j
  exact ⟨x,row_infinite Z hw sch hj r,r⟩

include Z in
private theorem row_eq (hw : M.IsOmega w) (sch : Schedule M w J)
    {l} (r : Row_d M w J j x) (s : Row_d M w J l y) (hit : MeetsInf_d M w x y) :
    j = l ∧ x = y := by
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  obtain_dep ⟨k, hx, hy, _⟩ := hit o ho
  obtain_dep ⟨i, ji⟩ := ((r k).mp hx).2
  obtain_dep ⟨u, lu⟩ := ((s k).mp hy).2
  obtain ⟨rfl, _⟩ := (sch.2 j i k ji).2.2 l u lu
  exact ⟨rfl, Z.1.eq_of_same_members x y (fun k => (r k).trans (s k).symm)⟩

include Z in
/-- Choose an antichain of internal infinite subsets ordered by inclusion.
Compatibility in this order is precisely infinite intersection. Only the
subcollection D is enumerated in the internal greedy construction. -/
private theorem choose_ad {B D} (all : ∀ x, M.mem x B ↔ InfiniteReal_d M w x)
    (sub : M.MemberSubset D B) :
    ∃ A, M.MemberSubset A D ∧
      (∀ x, M.mem x A → ∀ y, M.mem y A → MeetsInf_d M w x y → x = y) ∧
      ∀ x, M.mem x D → ∃ y, M.mem y A ∧ MeetsInf_d M w x y := by
  let φ : BinarySchema 0 := { code := closedₛ refines_m (.bound 1) .newest }
  have read p q : φ.denote (Definable.nilEnv w) p q ↔ M.MemberSubset p q :=
    readₛ refines_sat_l M (((Definable.nilEnv w).push p).push q) (.bound 1) .newest
  obtain_dep ⟨R, _, edge⟩ := ZF.exists_setRelationOn_of_denote zf pairs φ (Definable.nilEnv w) B
  have le p q : Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset p q :=
    (edge p q).trans (and_congr Iff.rfl (and_congr Iff.rfl (read p q)))
  have nz p (hp : M.mem p B) : p ≠ B := fun eq => KP.mem_irrefl_d kp B (eq ▸ hp)
  have ord : Cond_order_d M B R B :=
    ⟨fun p hp => (le p p).mpr ⟨hp, hp, fun _ h => h⟩,
     fun p q r hp _ hr pq qr => (le p r).mpr ⟨hp, hr,
       fun v hv => ((le q r).mp qr).2.2 v (((le p q).mp pq).2.2 v hv)⟩,
     fun p _ pb => (KP.mem_irrefl_d kp B ((le p B).mp pb).2.1).elim⟩
  obtain_dep ⟨A, ad, ant, meet⟩ := antichain_subset_l Z ord D
  refine ⟨A, ad, ?_, ?_⟩
  · intro x hx y hy hit
    have xb := sub x (ad x hx)
    have yb := sub y (ad y hy)
    obtain_dep ⟨z, inter⟩ := KP.intersection_exists_d kp x y
    have zx : M.MemberSubset z x := fun k hk => ((inter k).mp hk).1
    have zy : M.MemberSubset z y := fun k hk => ((inter k).mp hk).2
    have zb : M.mem z B := by
      refine (all z).mpr ⟨fun k hk => ((all x).mp xb).1 k (zx k hk), fun n hn => ?_⟩
      obtain_dep ⟨m, mx, my, nm⟩ := hit n hn
      exact ⟨m, (inter m).mpr ⟨mx, my⟩, nm⟩
    exact ant.2 x y hx hy ⟨z, ⟨zb, nz z zb, (le z x).mpr ⟨zb, xb, zx⟩⟩,
      (le z y).mpr ⟨zb, yb, zy⟩⟩
  intro x hx
  obtain_dep ⟨y, hy, z, zz, zy⟩ := meet x hx (sub x hx) (nz x (sub x hx))
  refine ⟨y, hy, fun n hn => ?_⟩
  obtain_dep ⟨m, mz, nm⟩ := ((all z).mp zz.1).2 n hn
  exact ⟨m, ((le z x).mp zz.2.2).2.2 m mz, ((le z y).mp zy).2.2 m mz, nm⟩

/-- An internal infinite MAD, as a subset of the supplied power set.
The enumerated collection has the rows of an injection ω×ω → ω and all
infinite sets almost disjoint from every row. Each row is therefore
forced into the chosen family by maximality in that collection. -/
theorem exists_mad (hw : M.IsOmega w) (power : M.IsPowerSetOf Q w) :
    ∃ A, M.MemberSubset A Q ∧ MadFamily_d pairs w A := by
  obtain_dep ⟨J, sch⟩ := schedule Z hw
  let η := (Definable.nilEnv w).push w
  let φ : UnarySchema 1 := { code := closedₛ infiniteReal_m (.bound 1) .newest }
  have real a : φ.denote η a ↔ InfiniteReal_d M w a :=
    readₛ infiniteReal_sat_l M (η.push a) (.bound 1) .newest
  obtain_dep ⟨B, mem⟩ := ZF.separation_exists_d zf φ η Q
  have all a : M.mem a B ↔ InfiniteReal_d M w a :=
    ⟨fun h => (real a).mp ((mem a).mp h).2,
      fun h => (mem a).mpr ⟨(power a).mpr h.1, (real a).mpr h⟩⟩
  let ρ := η.push J
  let ψ : UnarySchema 2 := { code := closedₛ eligible_m (.bound 2) (.bound 1) .newest }
  have read a : ψ.denote ρ a ↔ Eligible_d M w J a :=
    readₛ eligible_sat_l M Z.1 (ρ.push a) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨D, el⟩ := ZF.separation_exists_d zf ψ ρ B
  obtain_dep ⟨A, ad, ant, cover⟩ := choose_ad Z all
    (show M.MemberSubset D B from fun a h => ((el a).mp h).1)
  have large a ha := (all a).mp ((el a).mp (ad a ha)).1
  have rows j (hj : M.mem j w) a (row : Row_d M w J j a) : M.mem a A := by
    have big := row_infinite Z hw sch hj row
    obtain_dep ⟨b, hb, hit⟩ := cover a ((el a).mpr ⟨(all a).mpr big, (read a).mpr (Or.inl ⟨j, hj, row⟩)⟩)
    rcases (read b).mp ((el b).mp (ad b hb)).2 with ⟨i, _, r⟩ | no
    · exact (row_eq Z hw sch row r hit).2.symm ▸ hb
    · exact (no j hj a row hit).elim
  let χ : BinarySchema 2 := { code := closedₛ row_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have row j a : χ.denote ρ j a ↔ Row_d M w J j a :=
    readₛ row_sat_l M Z.1 ((ρ.push j).push a) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨F, fn, pick⟩ := ZFC.uniformize_formula_l pairs Z χ ρ (X := w) (Y := A) (by
    intro j hj
    obtain_dep ⟨a, r⟩ := row_exists Z (w := w) J j
    exact ⟨a, rows j hj a r, (row j a).mpr r⟩)
  refine ⟨A, fun a ha => (power a).mpr (large a ha).1, ⟨F, fn, ?_⟩, large, ant, ?_⟩
  · intro i j a ia ja
    have big := large a (fn.output_mem_of_pairMember ia)
    refine (row_eq Z hw sch ((row i a).mp (pick i a ia)) ((row j a).mp (pick j a ja)) ?_).1
    intro n hn
    obtain_dep ⟨m, ma, nm⟩ := big.2 n hn
    exact ⟨m, ma, ma, nm⟩
  intro x big
  by_cases ok : Eligible_d M w J x
  · exact cover x ((el x).mpr ⟨(all x).mpr big, (read x).mpr ok⟩)
  apply Classical.byContradiction
  intro no
  refine ok (Or.inr (fun j hj a r hit => no ⟨a, rows j hj a r, ?_⟩))
  intro n hn
  obtain_dep ⟨m, ma, mx, nm⟩ := hit n hn
  exact ⟨m, mx, ma, nm⟩

end Mad

end InfinitaryCombinatorics.CountableSupport
