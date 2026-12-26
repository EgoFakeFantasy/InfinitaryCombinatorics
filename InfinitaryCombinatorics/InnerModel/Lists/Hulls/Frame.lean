import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Parameter

/-! # A common construction for ordinary and measured operations

Only the downward closure of the lower hull and the storage of both
operations in the iterate are needed before projecting the cuts.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {U₀ X₀ P g : M.Domain}
variable {L n m J R' Q A' H₀ : M.Domain}

variable (site : WindowSite k w χ μ β s P X)
  (pair : AdjacentGrades k w P μ X A L n m G H F)

structure WindowFrame (k : M.Models KP) (s μ β X T G F : M.Domain) : Prop where
  top : M.mem μ X
  trans : M.TransitiveSet X
  closed : Rd_closed_d X
  low : M.IsSetFunctionFromTo (kp_pair_l k) G X X
  high : M.IsSetFunctionFromTo (kp_pair_l k) F X X
  old : M.mem G T
  new : M.mem F T
  down : ∀ U, Ra_tclosed_d X G U → M.MemberSubset s U →
    ∀ y, M.mem y β → M.mem y U → M.MemberSubset y U

include site pair in
theoremₛ AdjacentGrades.frame (step : Ja_step_d P X T) :
    WindowFrame k s μ β X T G F := by
  haveₛ⟨gt,_,ft⟩ := pair.store Z site.omega step
  exact ⟨pair.top,pair.order.trans_l Z,(pair.order.closed_l Z).1,pair.low.functions_l.1,
    (pair.jump Z site.omega).1,gt,ft,fun _ cl su _ =>
    site.closed_down C pair.order (fun _ h => (pair.cut.1 _ h).1) pair.low cl su⟩

variable (frame : WindowFrame k s μ β X T G F)
include site frame

theoremₛ WindowFrame.data (lm : M.MemberSubset l μ) (px : M.mem p X) :
    WindowData k X G F s μ p l := by
  have sub := frame.trans _ frame.top
  exact ⟨frame.closed,frame.low,frame.high,fun _ h => sub _ (site.sm _ h),sub,px,
    fun _ h => sub _ (lm _ h)⟩

theoremₛ WindowFrame.minimal_with
    (stable_for : ∀ p i, M.MemberSubset i χ → WindowData k X G F s μ p i →
      ∃ D, StableTail (M := M) X G F s p i μ β D)
    (start : UniformFill (M := M) X G F s μ β χ)
    (small : ∀ i, (∀ z, ¬ M.mem z i) → ¬ UniformFill (M := M) X G F s μ β i) :
    ∃ p i D Y, (∀ K, Rd_closed_d K → M.mem p K → M.mem β K ∧ M.mem μ K) ∧
      WindowData k X G F s μ p i ∧ StableTail (M := M) X G F s p i μ β D ∧
      M.IsOrdinal i ∧ M.MemberSubset i χ ∧ ShortClub I χ β Y ∧
      ∀ y, M.mem y Y ↔ ∃ j, M.mem j i ∧ WindowRow (M := M) X G F s D p β j y := by
  have ob := site.cut.1.1
  have oc := ob.mem site.cb
  have bm := site.regular.isCardinal.1.transitive _ site.bm
  have tx := frame.trans
  have mx := tx _ frame.top
  have bx := mx _ site.bm
  have sx : M.MemberSubset s X := fun _ h => mx _ (site.sm _ h)
  have cx : M.MemberSubset χ X := fun _ h => sx _ (site.ordinal.transitive _ site.cs _ h)
  have cl := frame.closed
  have fg := frame.low
  have ff := frame.high
  haveₛ⟨i,ic,li,hit,prior⟩ := least_uniform Z cl fg ff sx mx oc cx start small
  have ix : M.MemberSubset i X := fun _ h => cx _ (ic _ h)
  haveₛ⟨p,px,fill,anchors⟩ := hit.anchors Z cl fg ff sx mx ix bx frame.top
  have ib : M.MemberSubset i β := fun _ h => ob.transitive _ site.cb _ (ic _ h)
  have data := frame.data C site (show M.MemberSubset i μ from fun _ h => bm _ (ib _ h)) px
  haveₛ⟨D,stable⟩ := stable_for p i ic data
  have seeds := data.restrictSeeds Z stable.1.1.1
  haveₛ⟨W,h⟩ := seeds.window Z (fun _ a => a : M.MemberSubset i i)
  have bw : M.MemberSubset β W := fun _ xb => fill _ xb D stable.1 W h
  have miss t (ti : M.mem t i) K (u : WindowHull (M := M) X G F s D p t K)
      (bk : M.MemberSubset β K) : False := by
    apply prior t ti
    exact ⟨p,px,fun x xb => (stable.2 _ (li.1.transitive _ ti) K u x xb).mp (bk _ xb)⟩
  have down t (_ : M.mem t i) K (u : WindowHull (M := M) X G F s D p t K) :
      ∀ y, M.mem y β → M.mem y K → M.MemberSubset y K := by
    haveₛ⟨_,_,lo⟩ := u
    exact frame.down K lo.2.2.2.1 lo.1
  haveₛ⟨Y,short,read⟩ := window_club_at Z cl fg ff sx seeds.seeds px ix li ob ic miss h bw down
  exact ⟨p,i,D,Y,anchors,data,stable,li.1,ic,short,read⟩

theoremₛ WindowFrame.minimal (sb : M.MemberSubset s β)
    (ux : M.MemberSubset U₀ X₀) (it : Dj_iterate_d k d X₀ U₀ μ μ T V)
    (step : Ja_step_d P X T) (bd : M.MemberSubset β d)
    (start : UniformFill (M := M) X G F s μ β χ)
    (small : ∀ i, (∀ z, ¬ M.mem z i) → ¬ UniformFill (M := M) X G F s μ β i) :
    ∃ p i D Y, (∀ K, Rd_closed_d K → M.mem p K → M.mem β K ∧ M.mem μ K) ∧
      WindowData k X G F s μ p i ∧ StableTail (M := M) X G F s p i μ β D ∧
      M.IsOrdinal i ∧ M.MemberSubset i χ ∧ ShortClub I χ β Y ∧
      ∀ y, M.mem y Y ↔ ∃ j, M.mem j i ∧ WindowRow (M := M) X G F s D p β j y := by
  refine frame.minimal_with C site ?_ start small
  intro p i ic data
  haveₛ⟨_,xt,xt'⟩ := ja_step_spec_l K₀ step
  have ib : M.MemberSubset i β := fun _ h => site.cut.1.1.transitive _ site.cb _ (ic _ h)
  exact stable_tail C site.omega (site.wm C) site.regular ux it data xt' frame.old frame.new
    (xt _ data.param) (fun _ h => bd _ (sb _ h)) (fun _ h => bd _ (ib _ h)) bd
    (site.regular.isCardinal.1.transitive _ site.bm)

end InfinitaryCombinatorics.DoddJensen.Guessing
