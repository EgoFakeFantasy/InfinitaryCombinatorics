import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Cuts
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShiftBasis

/-! # Reading a row without choosing a club parameter

Only points surviving every club of seeds are recorded. Intersecting
with a prescribed club is cofinal among the allowed refinements. This
lets a comparison use a different club of fixed points each time.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


section
variable (e : Extensional M)

set_predicate Unavoidable / unavoidable_m (X G F s μ p i x) in M using e :=
  ⟪∀ D, Oc_club_d(μ,D) → ∀ H, WindowHull(X,G,F,s,D,p,i,H) → x ∈ H⟫

set_predicate ClubTrace / clubTrace_m (X G F s μ p ξ l B) in M using e :=
  ⟪∀ y, y ∈ B ↔ y ∈ ξ ∧ ∃ i ∈ l,
    ∀ x, x ∈ y ↔ x ∈ ξ ∧ Unavoidable(X,G,F,s,μ,p,i,x)⟫

end

variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β Y T R W E ξ l x y : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z


include Z in
theoremₛ ClubTrace.unique (h : ClubTrace (M := M) X G F s μ p ξ l A)
    (t : ClubTrace (M := M) X G F s μ p ξ l B) : A = B :=
  Z.1.eq_of_same_members _ _ fun y => (h y).trans (t y).symm

theoremₛ WindowData.restrictSeeds (a : WindowData k X G F s μ p l) (sub : M.MemberSubset D μ) :
    WindowData k X G F s D p l :=
  {a with seeds := fun x h => a.seeds x (sub x h)}

variable (hw : M.IsOmega w) (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
  (a : WindowData k X G F s μ p l)
include hw wm reg a

theoremₛ unavoidable_on (il : M.MemberSubset i l) (cd : Oc_club_d μ D) :
    Unavoidable (M := M) X G F s μ p i x ↔ ∀ E, Oc_club_d μ E → M.MemberSubset E D →
      ∀ H, WindowHull (M := M) X G F s E p i H → M.mem x H := by
  refine ⟨fun h E ce _ => h E ce,?_⟩
  intro h E ce K t
  haveₛ⟨A,ca,both⟩ := oc_inter_club_l I Z hw wm reg ce cd
  haveₛ⟨H,u⟩ := (a.restrictSeeds Z ca.1.1).window Z il
  exact u.shrink t (fun z h => ((both z).mp h).1) x (h A ca (fun z h => ((both z).mp h).2) H u)

variable (b : WindowData k Y R T s μ q l) (m : WindowMap k X G F s p Y R T q l j)
include b m

theoremₛ WindowMap.unavoidable (il : M.MemberSubset i l) (cd : Oc_club_d μ D)
    (fixed : ∀ z, M.mem z D → Rd_entry_d z z j) (xx : Rd_entry_d x x j) :
    Unavoidable (M := M) X G F s μ p i x ↔ Unavoidable (M := M) Y R T s μ q i x := by
  rw [unavoidable_on Z hw wm reg a il cd,unavoidable_on Z hw wm reg b il cd]
  refine forall_congr' fun E => imp_congr_right fun ce => imp_congr_right fun sub => ?_
  have de : Sends M j E E := fun z ze => ⟨z,ze,fixed _ (sub _ ze)⟩
  have ed : Hits M j E E := fun z ze => ⟨z,ze,fixed _ (sub _ ze)⟩
  have a' := a.restrictSeeds Z ce.1.1
  have b' := b.restrictSeeds Z ce.1.1
  constructor
  · intro f K t
    haveₛ⟨H,h⟩ := a'.window Z il
    exact (m.segment Z a' b' il h t de ed xx).mp (f H h)
  · intro f H h
    haveₛ⟨K,t⟩ := b'.window Z il
    exact (m.segment Z a' b' il h t de ed xx).mpr (f K t)

theoremₛ WindowMap.clubTrace (ol : M.IsOrdinal l) (cd : Oc_club_d μ D)
    (fixed : ∀ z, M.mem z D → Rd_entry_d z z j) (low : ∀ x, M.mem x ξ → Rd_entry_d x x j) :
    ClubTrace (M := M) X G F s μ p ξ l B ↔ ClubTrace (M := M) Y R T s μ q ξ l B := by
  refine forall_congr' fun y => iff_congr Iff.rfl (and_congr Iff.rfl ?_)
  refine exists_congr fun i => and_congr_right fun il => forall_congr' fun x =>
    iff_congr Iff.rfl (and_congr_right fun hx => ?_)
  exact m.unavoidable Z hw wm reg a b (ol.transitive _ il) cd fixed (low _ hx)

end InfinitaryCombinatorics.DoddJensen.Guessing
