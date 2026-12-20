import InfinitaryCombinatorics.InnerModel.StarSupports

/-! # Avoiding finitely many selected rows

A fresh row A has finite intersection with each row in the list p.
First choose bounds on these intersections. A bound on a finite
prefix then excludes every row selected up to a prescribed width,
as well as the selected isolated points.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
open YesMetaZFC.SetTheory.Combinatorics YesMetaZFC.SetTheory.Ideal

section
variable (I : kpair_convention_l.Interpretation M)

set_predicate MeetBound / meetBound_m (R i p l b) in M using I :=
  ⟪∀ A j B, Formula.satisfies_orderedPairMem_iff(i,A,R) →
    Formula.satisfies_orderedPairMem_iff(l,j,p) →
    Formula.satisfies_orderedPairMem_iff(j,B,R) → ∀ x ∈ A, x ∈ B → x ∈ b⟫

set_predicate SafeWidth / safeWidth_m (R i p v b) in M using I :=
  ⟪v ⊆ b ∧ ∀ l ∈ v, MeetBound(R,i,p,l,b)⟫

set_predicate AvoidAt / avoidAt_m (R i p h m n b) in M using I :=
  ⟪∀ v, Formula.satisfies_orderedPairMem_iff(n,v,h) →
    SafeWidth(R,i,p,v,b) ∧ SafeWidth(R,i,p,m,b)⟫

set_predicate AvoidList / avoidList_m (R i p h m f) in M using I :=
  ⟪∀ n b, Formula.satisfies_orderedPairMem_iff(n,b,f) → AvoidAt(R,i,p,h,m,n,b)⟫

end

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w κ R D i p h m N : M.Domain}

theoremₛ meetBounds (hw : M.IsOmega w) (ad : AdSeq I w D κ R)
    (ik : M.mem i κ) (pf : M.IsSetFunctionFromTo I p w κ)
    (out : ∀ l, ¬ M.PairMember I l i p) :
    ∃ r, M.IsSetFunctionFromTo I r w w ∧ ∀ l b, M.PairMember I l b r → MeetBound I R i p l b := by
  let φ : BinarySchema 3 := ⟨closedₛ meetBound_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases R (Fin.cases i (fun _ => p)), fun _ => R⟩
  have read l b : φ.denote ρ l b ↔ MeetBound I R i p l b := readₛ meetBound_sat_l I ..
  obtain_dep ⟨r, fn, graph⟩ := ZFC.uniformize_formula_l I C φ ρ (X := w) (Y := w) (by
    intro l lw
    obtain_dep ⟨A, _, ia⟩ := ad.1.2.2 i ik
    obtain_dep ⟨j, jk, lj⟩ := pf.2.2 l lw
    obtain_dep ⟨B, _, jb⟩ := ad.1.2.2 j jk
    have orth := ad.2.2 i j A B ia jb (fun e => out l (e.symm ▸ lj))
    obtainₛ T, inter := ⟪x ∈ A | x ∈ B⟫ via Z
    have fin := (fe_orth_iff_inter_l I Z inter).mp orth
    have sub : M.MemberSubset T w :=
      fun x xt => (ad.2.1 i A ia).1 x ((inter x).mp xt).1
    obtain_dep ⟨b, bw, bound⟩ := (fe_fin_iff_bound_l I Z hw sub).mp fin
    refine ⟨b, bw, (read l b).mpr ?_⟩
    intro A' j' B' ia' lj' jb' x xa xb
    obtain rfl := ad.1.1.2 i A A' ia ia'
    obtain rfl := pf.1.2 l j j' lj lj'
    obtain rfl := ad.1.1.2 j B B' jb jb'
    exact bound x ((inter x).mpr ⟨xa, xb⟩))
  exact ⟨r, fn, fun l b e => (read l b).mp (graph l b e)⟩

include C in
theoremₛ commonWidth (hw : M.IsOmega w) {a b}
    (aw : M.mem a w) (bw : M.mem b w) :
    ∃ c, M.mem c w ∧ M.MemberSubset a c ∧ M.MemberSubset b c := by
  rcases (hw.isOrdinal K).compare_eq_l Z.1 aw bw with rfl | ab | ba
  · exact ⟨a, aw, fun _ e => e, fun _ e => e⟩
  · exact ⟨b, bw, ((hw.isOrdinal K).mem bw).transitive a ab, fun _ e => e⟩
  exact ⟨a, aw, fun _ e => e, ((hw.isOrdinal K).mem aw).transitive b ba⟩

theoremₛ avoidFunction (hw : M.IsOmega w) (sp : M.IsFunctionSpace I N w w)
    (ad : AdSeq I w D κ R) (ik : M.mem i κ) (pf : M.IsSetFunctionFromTo I p w κ)
    (out : ∀ l, ¬ M.PairMember I l i p) (hn : M.mem h N) (mw : M.mem m w) :
    ∃ f, M.mem f N ∧ AvoidList I R i p h m f := by
  obtain_dep ⟨r, rn, bounds⟩ := meetBounds C hw ad ik pf out
  let φ : BinarySchema 5 := ⟨closedₛ avoidAt_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨Fin.cases R (Fin.cases i (Fin.cases p (Fin.cases h (fun _ => m)))), fun _ => R⟩
  have read n b : φ.denote ρ n b ↔ AvoidAt I R i p h m n b := readₛ avoidAt_sat_l I ..
  obtain_dep ⟨f, fn, graph⟩ := ZFC.uniformize_formula_l I C φ ρ (X := w) (Y := w) (by
    intro n nw
    obtain_dep ⟨v, vw, nv⟩ := ((sp h).mp hn).2.2 n nw
    obtain_dep ⟨u, uw, vu, mu⟩ := commonWidth C hw vw mw
    obtain_dep ⟨a, aw, cut⟩ := fe_prefix_bound_l I Z hw uw rn
    obtain_dep ⟨b, bw, ub, ab⟩ := commonWidth C hw uw aw
    have safe (l) (lu : M.mem l u) : MeetBound I R i p l b := by
      obtain_dep ⟨z, _, lz⟩ := rn.2.2 l (hw.transitive K u uw l lu)
      intro A j B ia lj jb x xa xb
      exact ab x (((hw.isOrdinal K).mem aw).transitive z (cut l z lu lz) x
        (bounds l z lz A j B ia lj jb x xa xb))
    refine ⟨b, bw, (read n b).mpr ?_⟩
    intro v' nv'
    obtain rfl := ((sp h).mp hn).1.2 n v v' nv nv'
    exact ⟨⟨fun x xv => ub x (vu x xv), fun l lv => safe l (vu l lv)⟩,
      fun x xm => ub x (mu x xm), fun l lm => safe l (mu l lm)⟩)
  exact ⟨f, (sp f).mpr fn, fun n b e => (read n b).mp (graph n b e)⟩

/-- A cutoff of a row defeats any selection of at most that width. -/
theoremₛ missed {F s g n f v a b}
    (sp : M.IsFunctionSpace I N w w) (fn : M.IsSetFunctionFromTo I F κ N)
    (gn : M.IsSetFunctionFromTo I g w w)
    (e : M.PairMember I i f F) (na : M.PairMember I n a f)
    (nb : M.PairMember I n b g) (le : M.MemberSubset b v)
    (safe : SafeWidth I R i p v a) : ¬ Caught I w R F s p g i n := by
  rintro ⟨b', x, nb', ⟨A, f', a', ia, e', na', xa, notin⟩, hit⟩
  obtain rfl := gn.1.2 _ _ _ nb nb'
  obtain rfl := fn.1.2 _ _ _ e e'
  obtain rfl := ((sp _).mp (fn.output_mem_of_pairMember e)).1.2 _ _ _ na na'
  apply notin
  rcases hit with xb | ⟨_, l, lb, j, lj, B, _, _, jb, _, _, xb, _⟩
  · exact safe.1 x (le x xb)
  exact safe.2 l (le l lb) A j B ia lj jb x xa xb

end InfinitaryCombinatorics.DoddJensen
