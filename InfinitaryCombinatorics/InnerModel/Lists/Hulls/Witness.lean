import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Site
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Obstruction

/-! # Consecutive grades giving a short club with registered initial segments

The input moves only through the higher operation. At the least
successful length all smaller windows are bounded, uniformly on one
critical tail. No extra assumptions about the collapsed levels enter
the statement.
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
include site

include pair
theoremₛ WindowSite.short (sb : M.MemberSubset s β)
    (board : TraceBoard I χ μ P s A' Q)
    (ux : M.MemberSubset U₀ X₀) (it : Dj_iterate_d k d X₀ U₀ μ μ T V)
    (step : Ja_step_d P X T) (bd : M.MemberSubset β d)
    (start : UniformFill (M := M) X G F s μ β χ)
    (small : ∀ i, (∀ z, ¬ M.mem z i) → ¬ UniformFill (M := M) X G F s μ β i) :
    ∃ Y, ShortClub I χ β Y ∧ ListTraces I Q β Y := by
  have ob := site.cut.1.1
  have oc := ob.mem site.cb
  have bm := site.regular.isCardinal.1.transitive _ site.bm
  have tx := pair.order.trans_l Z
  have mx := tx _ pair.top
  have bx := mx _ site.bm
  have sx : M.MemberSubset s X := fun _ h => mx _ (site.sm _ h)
  have cx : M.MemberSubset χ X := fun _ h => sx _ (site.ordinal.transitive _ site.cs _ h)
  have cl := (pair.order.closed_l Z).1
  have fg := pair.low.functions_l.1
  have ff := (pair.jump Z site.omega).1
  haveₛ⟨i,ic,li,hit,prior⟩ := least_uniform Z cl fg ff sx mx oc cx start small
  have ix : M.MemberSubset i X := fun _ h => cx _ (ic _ h)
  haveₛ⟨p,px,fill,anchors⟩ := hit.anchors Z cl fg ff sx mx ix bx pair.top
  have ib : M.MemberSubset i β := fun _ h => ob.transitive _ site.cb _ (ic _ h)
  have data := pair.data Z site.sm (show M.MemberSubset i μ from fun _ h => bm _ (ib _ h)) px
  haveₛ⟨gt,_,ft⟩ := pair.store Z site.omega step
  haveₛ⟨_,xt,xt'⟩ := ja_step_spec_l K₀ step
  haveₛ⟨D,stable⟩ := stable_tail C site.omega (site.wm C) site.regular ux it data xt' gt ft
    (xt _ px) (fun _ h => bd _ (sb _ h)) (fun _ h => bd _ (ib _ h)) bd bm
  have seeds := data.restrictSeeds Z stable.1.1.1
  haveₛ⟨W,h⟩ := seeds.window Z (fun _ a => a : M.MemberSubset i i)
  have bw : M.MemberSubset β W := fun _ xb => fill _ xb D stable.1 W h
  have miss t (ti : M.mem t i) K (u : WindowHull (M := M) X G F s D p t K)
      (bk : M.MemberSubset β K) : False := by
    apply prior t ti
    exact ⟨p,px,fun x xb => (stable.2 _ (li.1.transitive _ ti) K u x xb).mp (bk _ xb)⟩
  have down t (_ : M.mem t i) K (u : WindowHull (M := M) X G F s D p t K) :
      ∀ y, M.mem y β → M.mem y K → M.MemberSubset y K := by
    haveₛ⟨_,_,_,_,_,col⟩ := site.collapse C pair anchors stable.1 u
    haveₛ⟨_,_,lo⟩ := u
    exact fun _ yb yk => site.down C tx col lo.1 yb yk
  haveₛ⟨Y,short,read⟩ := window_club_at Z cl fg ff sx seeds.seeds px ix li ob ic miss h bw down
  exact ⟨Y,short,site.traces C pair anchors data stable board li.1 ic short.1 read⟩

end InfinitaryCombinatorics.DoddJensen.Guessing
