import Formalizations.CHBracket.CutTable
import Formalizations.CHBracket.Synchronized

/-!
# Reading the cut of a family from its representative

The same parameter j represents both the ordinal of the cut and
the condition to be restricted. At the first new coordinate this
recovers the constant ground prefix.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Hull
variable {κ : Cardinal.{0}} (M : Hull κ) [OrderBot (Stage κ)]
open Family Plan

variable {M} {s : WithTop M.Later} {p : M.Star} {q : Iter M.W}

theorem Link.truncate (m : M.Link p q) (a : M.Later) :
    M.Link ((p.cut a).cut ⊤) (prefixPlan (↑a.val) q) where
  old i := by
    rw [prefix_supp,WithTop.coe_lt_coe,and_iff_left (M.earlier i a)]
    exact m.old i
  later x i := by
    simp only [prefix_supp,Family.cut_tail,WithTop.coe_lt_coe,m.later x i]
    simpa only [WithTop.coe_lt_coe, Subtype.coe_lt_coe, Family.cut_tail,prefixPlan] using! (prefix_supp (↑a) (p.tail x) i).symm
  oldDom i ν := by
    rw [prefix_dom,WithTop.coe_lt_coe,and_iff_left (M.earlier i a)]
    exact m.oldDom i ν
  laterDom x i ν := by
    simp only [prefix_dom,Family.cut_tail,WithTop.coe_lt_coe,m.laterDom x i ν]
    simpa only [WithTop.coe_lt_coe, Subtype.coe_lt_coe, Family.cut_tail,prefixPlan] using! (prefix_dom (↑a) (p.tail x) i ν).symm
  output x y := by
    funext j
    rw [prefix_out,m.output]
    rcases M.split j with ⟨i,rfl⟩|⟨i,rfl⟩
    · rw [ite_eq_left (WithTop.coe_lt_coe.mpr (M.earlier i a)),weave_old,weave_old]
      rfl
    rw [weave_new,weave_new,weave_new]
    simpa only [WithTop.coe_lt_coe, Subtype.coe_lt_coe, Family.cut_tail,prefixPlan] using! (prefix_out (↑a) (p.tail x) y i).symm
  oldPay i ν x y := by
    rw [prefix_pay,ite_eq_left (WithTop.coe_lt_coe.mpr (M.earlier i a))]
    exact m.oldPay i ν x y
  laterPay i ν x y := by
    rw [prefix_pay,m.laterPay]
    simpa only [WithTop.coe_lt_coe, Subtype.coe_lt_coe, Family.cut_tail,prefixPlan] using! (prefix_pay (↑a) (p.tail x) i ν y).symm

variable (M) [M.Prepared]

def level (s : WithTop M.Later) (j : Stage κ) : WithTop (Stage κ) :=
  s.map fun a => M.component j a.val

theorem sample_cut (r : M.Star) (s : WithTop M.Later) :
    M.sample ((r.cut s).cut ⊤) =ᶠ[M.U]
      fun j => prefixPlan (M.level s j) (M.sample r j) := by
  induction s with
  | top => simp [level,prefixPlan]
  | coe a =>
    obtain ⟨S,ct,h⟩ := M.sample_rep r
    have moved : M.Represents (prefixPlan (↑a.val) (M.joined r))
        (fun j => prefixPlan (M.level (↑a) j) (M.sample r j)) := by
      let T := insert a.val S
      refine ⟨T,ct.insert _,(h.and (M.component_place (ct.insert a.val))).mono fun j u => ?_⟩
      exact (u.1.enlarge (subset_insert _ _) u.2).truncate fun i hi => by
        simp only [level,WithTop.map_coe,WithTop.coe_lt_coe]
        exact u.2.lt _ hi _ (mem_insert _ _)
    rw [← (M.joined_link _).unique ((M.joined_link r).truncate a)] at moved
    exact (M.sample_rep _).unique moved

theorem sample_base (r : M.Star) :
    (fun j => prefixPlan (M.level ⊥ j) (M.sample r j)) =ᶠ[M.U] (fun _ => r.base) := by
  refine (M.sample_cut r ⊥).symm.trans ?_
  rw [Family.initial (r.cut ⊥)]
  have eq : (Family.pair r.base ⊤ : M.Step ⊥).cut ⊤ = M.plain r.base := by
    refine Family.ext rfl ?_
    funext x
    simp [plain,Family.pair]
    refine Plan.ext ?_ ?_ ?_ ?_
    · ext; exact iff_of_false (fun h => h.1.elim) (fun h => h.elim)
    · funext x i; exact Plan.cut_f _ (WithTop.coe_lt_top _) _
    · ext; exact iff_of_false (fun h => h.1.elim) (fun h => h.elim)
    funext i ν x; exact Plan.cut_pay _ (WithTop.coe_lt_top _) _ _
  rw [Family.cut_base,eq]
  exact M.on_constants _

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
