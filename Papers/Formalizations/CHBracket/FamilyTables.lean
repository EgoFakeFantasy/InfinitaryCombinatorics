import Formalizations.CHBracket.LiftCuts
import Formalizations.CHBracket.LocalLogic
import Formalizations.CHBracket.First

/-!
# Tables of lifted conditions

A row of lifted conditions has a joint representative on the two
indices. A prefix is represented by truncating this same table.
Evaluating the first cut by weak amenability produces a row of
ground prefixes in the original hull.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {κ : Cardinal.{0}} [OrderBot (Stage κ)]

def fillPrefix (a : WithTop (Stage κ)) (p q : P κ) : P κ :=
  if h : ∃ r ≤ p, prefixPlan a r = q then h.choose else q

namespace Hull
variable (M : Hull κ)
open Family Plan

class Levels (M : Hull κ) [OrderBot (Stage κ)] : Prop where
  enumP : M.Enumerates (P κ)
  eqP : M.Allows₂ (fun a b : P κ => a = b)
  some : M.Allows (fun a : Stage κ => (a : WithTop (Stage κ)))
  take : M.Allows₂ (prefixPlan (D := @Chip (Stage κ) _))
  fill : M.Allows₃ (fillPrefix (κ := κ))

omit [OrderBot (Stage κ)] in
include M in
theorem height_size : #(WithTop (Stage κ)) ≤ κ := by
  change #(Option (Stage κ)) ≤ κ
  rw [mk_option,mk_ord_toType,add_one_eq M.unc.le]

theorem levels : ∀ᶠ N in fine M.inaccessible, N.Levels (κ := κ) := by
  have p := M.iteration_size
  filter_upwards [enumerates M.inaccessible p,
    fine_map₂ M.inaccessible p p (fun a b => a = b),
    fine_map M.inaccessible (mk_ord_toType κ).le (fun a : Stage κ => (a : WithTop (Stage κ))),
    fine_map₂ M.inaccessible M.height_size p (prefixPlan (D := @Chip (Stage κ) _)),
    fine_map₃ M.inaccessible M.height_size p p (fillPrefix (κ := κ))] with N a b c d e
  exact ⟨a,b,c,d,e⟩

theorem Link.determines {M : Hull κ} {p : Iter M.W} {r t : M.Star}
    (u : M.Link r p) (v : M.Link t p) : r = t := by
  refine Family.ext ?_ ?_
  · apply Plan.ext
    · ext i; rw [← u.old,← v.old]
    · funext x
      simpa only [pre_weave] using
        congrArg M.pre ((u.output x default).symm.trans (v.output x default))
    · ext ⟨i,ν⟩; rw [← u.oldDom,← v.oldDom]
    funext i ν x
    exact Chip.ext (M.diag_inj ((u.oldPay i ν x default).symm.trans (v.oldPay i ν x default)))
  funext x
  apply Plan.ext
  · ext i; rw [← u.later,← v.later]
  · funext y
    simpa only [post_weave] using congrArg M.post ((u.output x y).symm.trans (v.output x y))
  · ext ⟨i,ν⟩; rw [← u.laterDom,← v.laterDom]
  funext i ν y
  exact (u.laterPay i ν x y).symm.trans (v.laterPay i ν x y)

variable [M.Prepared] {s t : WithTop M.Later}

theorem sample_inj {r q : M.Star} (h : M.sample r =ᶠ[M.U] M.sample q) : r = q := by
  have eq := ((M.sample_rep r).congr h).identical (M.sample_rep q)
  apply (M.joined_link r).determines
  rw [eq]
  exact M.joined_link q

omit [M.Prepared] in
theorem pad_inj {p q : M.Step s} (h : p.cut ⊤ = q.cut ⊤) : p = q := by
  simpa only [Family.cut_cut _ (show s ≤ ⊤ from le_top),Family.cut_self] using
    congrArg (fun r : M.Star => r.cut s) h

def Coded (f : Stage κ → M.Step s) : Prop :=
  ∃ b : Stage κ → Stage κ → P κ, M.Grid b ∧
    ∀ i, M.sample ((f i).cut ⊤) =ᶠ[M.U] b i

theorem coded_top {f : Stage κ → M.Star} :
    M.Coded f ↔ ∃ b : Stage κ → Stage κ → P κ, M.Grid b ∧
      ∀ i, M.sample (f i) =ᶠ[M.U] b i := by simp only [Coded,Family.cut_self]

theorem lift_rows {b : Stage κ → Stage κ → P κ} (h : M.Grid b) :
    ∃ f : Stage κ → M.Star, M.Coded f ∧ ∀ i, M.sample (f i) =ᶠ[M.U] b i := by
  choose f e using fun i => M.every (b i) (h.row i)
  exact ⟨f,M.coded_top.mpr ⟨_,h,e⟩,e⟩

variable [M.Levels]

theorem level_good (s : WithTop M.Later) : M.Good (M.level s) := by
  induction s with
  | top => exact M.fixed ⊤
  | coe a => exact Levels.some (M.component_good a.val)

variable {M} {f : Stage κ → M.Step s}

omit [M.Levels] in
theorem Coded.padded (h : M.Coded f) : M.Coded (fun i => (f i).cut ⊤) :=
  M.coded_top.mpr h

theorem Coded.cut (h : M.Coded f) (t : WithTop M.Later) :
    M.Coded (fun i => (f i).cut t) := by
  obtain ⟨b,m,e⟩ := h
  refine ⟨_,Levels.take.grid (M.level_good t).secondCol m,fun i => ?_⟩
  have u := M.sample_cut ((f i).cut ⊤) t
  rw [Family.cut_cut _ (show t ≤ ⊤ from le_top)] at u
  exact u.trans ((e i).mono fun j l => congrArg (prefixPlan (M.level t j)) l)

theorem Coded.base (h : M.Coded f) : M.Good (fun i => (f i).base) := by
  obtain ⟨b,m,e⟩ := h
  refine (Levels.take.grid (M.level_good ⊥).secondCol m).constants
    Levels.enumP Levels.eqP _ fun i => ?_
  filter_upwards [(e i).symm,M.sample_base ((f i).cut ⊤)] with j a k
  exact (congrArg (prefixPlan (M.level ⊥ j)) a).trans k

end Hull

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
