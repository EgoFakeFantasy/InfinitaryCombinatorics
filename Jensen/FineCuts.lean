import FineUnion

/-! # Initial segments of a schedule

We index a location by a downward closed set of instructions, so the
supremum of a chain of locations is simply a union. This convention
includes both the empty cut and the full schedule. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U B W s t r v X Y e f i p q : M.Domain}

set_predicate Same_d / same_m (x y) in M := ⟪Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

set_predicate Seg_d / seg_m (W s t) in M :=
  ⟪Formula.satisfies_subset_iff(t,s) ∧
    ∀ x ∈ t, ∀ y ∈ s, rd_entry0_sat_l(y,x,W) → y ∈ t⟫

set_predicate Earlier_d / earlier_m (W s t) in M :=
  ⟪Seg_d(W,s,t) ∧ ∃ x ∈ s, x ∉ t⟫

set_predicate Pred_d / pred_m (W s e t) in M :=
  ⟪∀ x, x ∈ t ↔ x ∈ s ∧ rd_entry0_sat_l(x,e,W)⟫

/-- Use the order on the entire schedule without recoding it after
each restriction. -/
structure Order (W s : M.Domain) : Prop where
  irr : ∀ e, M.mem e s → ¬ Rd_entry_d e e W
  trans : ∀ {e f g}, M.mem e s → M.mem f s → M.mem g s →
    Rd_entry_d e f W → Rd_entry_d f g W → Rd_entry_d e g W
  cmp : ∀ {e f}, M.mem e s → M.mem f s → e = f ∨ Rd_entry_d e f W ∨ Rd_entry_d f e W
  least : ∀ t, M.MemberSubset t s → (∃ x, M.mem x t) →
    ∃ x, M.mem x t ∧ ∀ y, M.mem y t → x = y ∨ Rd_entry_d x y W

theoremₛ toOrder (Z : M.Models ZF) (o : M.IsSetCodedWellOrder (pairs Z) W s) : Order W s := by
  refine ⟨o.linear.2.1.1,fun {_ _ _} a b c => o.linear.2.1.2 _ a _ b _ c,
    fun {_ _} a b => (o.linear.2.2 _ a _ b).imp_left (Z.1.eq_of_same_members _ _),?_⟩
  intro t sub ne
  obtain ⟨x,xt,h⟩ := o.least t sub ne
  exact ⟨x,xt,fun y yt => (h y yt).imp_left (Z.1.eq_of_same_members _ _)⟩

theoremₛ Order.sub (o : Order W s) (ts : M.MemberSubset t s) : Order W t :=
  ⟨fun e h => o.irr e (ts e h),
   fun {_ _ _} a b c => o.trans (ts _ a) (ts _ b) (ts _ c),
   fun {_ _} a b => o.cmp (ts _ a) (ts _ b),
   fun r rt => o.least r fun e h => ts e (rt e h)⟩

theoremₛ Order.asymm (o : Order W s) (he : M.mem e s) (hf : M.mem f s)
    (ef : Rd_entry_d e f W) : ¬ Rd_entry_d f e W :=
  fun fe => o.irr e he (o.trans he hf he ef fe)

theoremₛ Seg_d.refl (W s : M.Domain) : Seg_d W s s :=
  ⟨fun _ => id,fun _ _ _ h _ => h⟩

theoremₛ Seg_d.trans (h : Seg_d W s t) (g : Seg_d W t r) : Seg_d W s r :=
  ⟨fun x hx => h.1 x (g.1 x hx),fun x hx y hy yx =>
    g.2 x hx y (h.2 x (g.1 x hx) y hy yx) yx⟩

theoremₛ Seg_d.between (h : Seg_d W s t) (g : M.MemberSubset r s)
    (tr : M.MemberSubset t r) : Seg_d W r t :=
  ⟨tr,fun x hx y hy => h.2 x hx y (g y hy)⟩

theoremₛ Seg_d.before (h : Seg_d W s t) (o : Order W s) (et : M.mem e t)
    (fs : M.mem f s) (ft : ¬ M.mem f t) : Rd_entry_d e f W := by
  rcases o.cmp (h.1 e et) fs with eq|lt|gt
  · exact (ft (eq ▸ et)).elim
  · exact lt
  · exact (ft (h.2 e et f fs gt)).elim

theoremₛ Seg_d.compare (h : Seg_d W s t) (o : Order W s) (g : Seg_d W s r) :
    M.MemberSubset t r ∨ M.MemberSubset r t := by
  classical
  by_cases ex : ∃ x, M.mem x t ∧ ¬ M.mem x r
  · obtain ⟨x,xt,xr⟩ := ex
    exact Or.inr fun y yr => h.2 x xt y (g.1 y yr) (g.before o yr (h.1 x xt) xr)
  exact Or.inl fun x xt => Classical.byContradiction fun xr => ex ⟨x,xt,xr⟩

theoremₛ earlier_or_eq (Z : M.Models ZF) (h : Seg_d W s t) :
    Earlier_d W s t ∨ t = s := by
  classical
  by_cases ex : ∃ x, M.mem x s ∧ ¬ M.mem x t
  · exact Or.inl ⟨h,ex⟩
  exact Or.inr (Z.1.eq_of_same_members _ _ fun x => ⟨h.1 x,
    fun xs => Classical.byContradiction fun xt => ex ⟨x,xs,xt⟩⟩)

theoremₛ pred_ex (Z : M.Models ZF) (W s e : M.Domain) : ∃ t, Pred_d W s e t := by
  obtainₛ t, read := ⟪x ∈ s | rd_entry0_sat_l(x,e,W)⟫
  exact ⟨t,read⟩

theoremₛ Pred_d.earlier (h : Pred_d W s e t) (o : Order W s) (he : M.mem e s) :
    Earlier_d W s t :=
  ⟨⟨fun x hx => ((h x).mp hx).1,fun x hx y hy yx =>
    (h y).mpr ⟨hy,o.trans hy ((h x).mp hx).1 he yx ((h x).mp hx).2⟩⟩,
   e,he,fun et => o.irr e he ((h e).mp et).2⟩

theoremₛ Earlier_d.pred (Z : M.Models ZF) (h : Earlier_d W s t) (o : Order W s) :
    ∃ e, M.mem e s ∧ Pred_d W s e t := by
  classical
  obtainₛ D, d := ⟪x ∈ s | x ∉ t⟫
  obtain ⟨e,ed,least⟩ := o.least D (fun x hx => ((d x).mp hx).1)
    (h.2.imp fun x hx => (d x).mpr hx)
  obtain ⟨es,et⟩ := (d e).mp ed
  refine ⟨e,es,fun x => ⟨fun xt => ⟨h.1.1 x xt,h.1.before o xt es et⟩,?_⟩⟩
  rintro ⟨xs,xe⟩
  apply Classical.byContradiction
  intro xt
  rcases least x ((d x).mpr ⟨xs,xt⟩) with eq|ex
  · subst x
    exact o.irr e es xe
  exact o.asymm es xs ex xe

/-- Least cut containing every instruction whose support is in X. -/
set_predicate Reach_d / reach_m (W s X t) in M :=
  ⟪∀ e, e ∈ t ↔ e ∈ s ∧ ∃ f ∈ s, On_d(f,X) ∧
    (Same_d(e,f) ∨ rd_entry0_sat_l(e,f,W))⟫

theoremₛ reach_ex (Z : M.Models ZF) (W s X : M.Domain) : ∃ t, Reach_d W s X t := by
  obtainₛ t, read := ⟪e ∈ s | ∃ f ∈ s, On_d(f,X) ∧
    (Same_d(e,f) ∨ rd_entry0_sat_l(e,f,W))⟫
  exact ⟨t,read⟩

theoremₛ Reach_d.seg (h : Reach_d W s X t) (o : Order W s) : Seg_d W s t := by
  refine ⟨fun e he => ((h e).mp he).1,?_⟩
  intro e et a as' ae
  obtain ⟨es,f,fs,onf,ef⟩ := (h e).mp et
  exact (h a).mpr ⟨as',f,fs,onf,Or.inr
    (ef.elim (fun eq => eq ▸ ae) (o.trans as' es fs ae))⟩

theoremₛ Reach_d.hit (h : Reach_d W s X t) (es : M.mem e s) (a : On_d e X) :
    M.mem e t := (h e).mpr ⟨es,e,es,a,Or.inl rfl⟩

theoremₛ Reach_d.least (h : Reach_d W s X t) (cut : Seg_d W s r)
    (hit : ∀ e, M.mem e s → On_d e X → M.mem e r) : M.MemberSubset t r := by
  intro e et
  obtain ⟨es,f,fs,onf,ef⟩ := (h e).mp et
  have fr := hit f fs onf
  exact ef.elim (fun eq => eq.symm ▸ fr) (cut.2 f fr e es)

theoremₛ Reach_d.mono (h : Reach_d W s X t) (o : Order W s) (g : Reach_d W s Y r)
    (sub : M.MemberSubset X Y) : M.MemberSubset t r :=
  h.least (g.seg o) fun _ es a => g.hit es (a.mono sub)

theoremₛ Reach_d.hull (Z : M.Models ZF) (h : Reach_d W s X t)
    (o : Order W s) (gen : Hull_d U B s i p q X) : Hull_d U B t i p q X :=
  gen.restrict Z (h.seg o).1 (fun _ es => h.hit es)

end InfinitaryCombinatorics.Jensen.Fine
