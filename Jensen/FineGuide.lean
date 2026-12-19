import FineSteering

/-! # Uniqueness of the steering data

Compare two parameter sets at the greatest ordinal where they differ.
If the other steering ordinal is below that difference, one of the
defining bounds on a parameter fails. If it is above, its limit
property gives a smaller steering ordinal with full reach. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U B W s t r β p q i j a b c X Y x y e : M.Domain}

variable {Z : M.Models ZF}

theoremₛ Guide_d.no_last (H : Critical Z ω U B W s β p b)
    (g : Guide_d (pairs Z) ω U B W s β p q a)
    (h : Guide_d (pairs Z) ω U B W s β p r c)
    (tq : M.mem t q) (tr : ¬ M.mem t r)
    (same : ∀ z, M.mem t z → (M.mem z q ↔ M.mem z r)) : False := by
  classical
  have qb := g.2.2.1.2.1
  have rb := h.2.2.1.2.1
  have tb := qb t tq
  have to' := H.bl.1.mem tb
  obtain ⟨at',pin⟩ := g.2.2.1.2.2.1 t tq
  by_cases tc : M.mem t c
  · obtain ⟨j,jc,tj⟩ := h.2.1 t tc
    have jb := H.bl.1.transitive c h.1 j jc
    have tj' := (H.bl.1.mem jb).transitive _ tj
    apply h.2.2.2 j jc
    apply g.2.2.1.2.2.2.full H.toBasis (H.iu jb) H.pu (sub_comp rb H.bu)
    rintro z (za|zq)
    · exact Or.inl (tj' _ (at' _ za))
    rcases H.bl.1.compare_eq_l Z.1 (qb z zq) tb with eq|zt|tz
    · exact Or.inl (eq.symm ▸ tj)
    · exact Or.inl (tj' _ zt)
    · exact Or.inr ((same z tz).mp zq)
  · have ct := sub_of_not_lt Z (H.bl.1.mem h.1) to' tc
    obtain ⟨T,d⟩ := above_ex Z q t
    apply pin T d
    apply h.2.2.1.2.2.2.full H.toBasis (H.iu tb) H.pu
      (fun z zt => H.bu z (qb z ((d z).mp zt).1))
    rintro z (zc|zr)
    · exact Or.inl (ct z zc)
    rcases H.bl.1.compare_eq_l Z.1 (rb z zr) tb with eq|zt|tz
    · exact (tr (eq ▸ zr)).elim
    · exact Or.inl zt
    · exact Or.inr ((d z).mpr ⟨(same z tz).mpr zr,tz⟩)

theoremₛ Guide_d.unique (H : Critical Z ω U B W s β p b)
    (g : Guide_d (pairs Z) ω U B W s β p q a)
    (h : Guide_d (pairs Z) ω U B W s β p r c) : q = r ∧ a = c := by
  classical
  have qeq : q = r := by
    obtainₛ T, add := ⟪q ∪ r⟫
    have tf := ZF.finite_union_l (pairs Z) Z H.hw g.2.2.1.1 h.2.2.1.1 add
    have tb : M.MemberSubset T β := fun z zt =>
      ((add z).mp zt).elim (g.2.2.1.2.1 z) (h.2.2.1.2.1 z)
    obtainₛ D, d := ⟪z ∈ T | ¬ (z ∈ q ↔ z ∈ r)⟫
    have dt : M.MemberSubset D T := fun z zd => ((d z).mp zd).1
    by_cases ne : ∃ z, M.mem z D
    · obtain ⟨t,td,max⟩ := ZF.finite_max_l (pairs Z) Z H.hw H.bl.1
        (ZF.finite_subset_l (pairs Z) Z tf dt) (sub_comp dt tb) ne
      have diff := (d t).mp td
      have same z (tz : M.mem t z) : M.mem z q ↔ M.mem z r := by
        by_cases zt : M.mem z T
        · apply Classical.byContradiction
          intro n
          rcases max z ((d z).mpr ⟨zt,n⟩) with l|eq
          · exact KP.mem_irrefl_d (ZF.modelsKP Z) t
              ((H.bl.1.mem (tb t diff.1)).transitive z l _ tz)
          · exact KP.mem_irrefl_d (ZF.modelsKP Z) t (eq ▸ tz)
        exact ⟨fun zq => (zt ((add z).mpr (Or.inl zq))).elim,
          fun zr => (zt ((add z).mpr (Or.inr zr))).elim⟩
      rcases (add t).mp diff.1 with tq|tr
      · exact (g.no_last H h tq (fun tr => diff.2 ⟨fun _ => tr,fun _ => tq⟩) same).elim
      · exact (h.no_last H g tr (fun tq => diff.2 ⟨fun _ => tr,fun _ => tq⟩)
          (fun z tz => (same z tz).symm)).elim
    exact Z.1.eq_of_same_members _ _ fun z =>
      ⟨fun zq => Classical.byContradiction fun zr =>
        ne ⟨z,(d z).mpr ⟨(add z).mpr (Or.inl zq),fun e => zr (e.mp zq)⟩⟩,
       fun zr => Classical.byContradiction fun zq =>
        ne ⟨z,(d z).mpr ⟨(add z).mpr (Or.inr zr),fun e => zq (e.mpr zr)⟩⟩⟩
  subst r
  refine ⟨rfl,?_⟩
  rcases H.bl.1.compare_eq_l Z.1 g.1 h.1 with e|ac|ca
  · exact e
  · exact (h.2.2.2 _ ac g.2.2.1.2.2.2).elim
  · exact (g.2.2.2 _ ca h.2.2.1.2.2.2).elim

end InfinitaryCombinatorics.Jensen.Fine
