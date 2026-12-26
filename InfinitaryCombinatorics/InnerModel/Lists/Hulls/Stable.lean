import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Displace

/-! # A single critical tail stabilizes all earlier rows

The same tail works for every input t ⊆ l and every output below β.
Replacing its club parameter by the universal reading gives an exact
equality of cuts, including at repeated row values.
-/

noncomputable section
namespace InfinitaryCombinatorics.DoddJensen.Guessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.Internal
universe u
variable {M : Structure.{u}}


variable (e : Extensional M) in
set_predicate StableTail / stableTail_m (X G F s p l μ β D) in M using e :=
  ⟪Oc_club_d(μ,D) ∧ ∀ t, t ⊆ l → ∀ H, WindowHull(X,G,F,s,D,p,t,H) →
    ∀ x ∈ β, x ∈ H ↔ Unavoidable(X,G,F,s,μ,p,t,x)⟫


variable {X F G s D p q i j U V H K A B z : M.Domain}
variable {w χ μ β N δ t a b c r d Y T R W E ξ l x y : M.Domain}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K₀" => ZF.models_kpi_l Z

variable {U₀ X₀ P g : M.Domain}

theoremₛ controlled_tail (hw : M.IsOmega w) (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (run : Dj_high_run_m k d X₀ U₀ μ T V) (data : WindowData k X G F s μ p l)
    (cm : M.mem δ μ) (control : ShiftControl k X G F s p l run.N μ β δ) :
    ∃ D, StableTail (M := M) X G F s p l μ β D := by
  haveₛ⟨δ,dm,move⟩ := controlled_moves C hw wm reg run cm control
  haveₛ⟨D,cd,tail⟩ := run.tail_club_l Z dm
  refine ⟨D,cd,?_⟩
  intro t tl H u x xb
  exact ⟨move.low_return C hw wm reg data tl run.column (reg.isCardinal.1.mem dm) tail u xb,
    fun h => h D cd H u⟩

theoremₛ stable_tail (hw : M.IsOmega w) (wm : M.mem w μ) (reg : M.IsRegularCardinal I μ)
    (ux : M.MemberSubset U₀ X₀) (it : Dj_iterate_d k d X₀ U₀ μ μ T V)
    (data : WindowData k X G F s μ p l) (xt : M.mem X T) (gt : M.mem G T)
    (ft : M.mem F T) (pt : M.mem p T) (sd : M.MemberSubset s d)
    (ld : M.MemberSubset l d) (bd : M.MemberSubset β d) (bm : M.MemberSubset β μ) :
    ∃ D, StableTail (M := M) X G F s p l μ β D := by
  obtain ⟨run⟩ := it.run_l Z
  haveₛ⟨δ,dm,control⟩ := packed_control C hw wm reg run ux data xt gt ft pt sd ld bd bm
  exact controlled_tail C hw wm reg run data dm control

variable (stable : StableTail (M := M) X G F s p l μ β D)
    (data : WindowData k X G F s μ p l)
include stable data

theoremₛ StableTail.row (tl : M.MemberSubset t l) (xb : M.MemberSubset ξ β) :
    WindowRow (M := M) X G F s D p ξ t y ↔
      ∀ z, M.mem z y ↔ M.mem z ξ ∧ Unavoidable (M := M) X G F s μ p t z := by
  constructor
  · rintro ⟨H,h,read⟩
    exact fun z => (read z).trans (and_congr_right fun zx => stable.2 _ tl _ h _ (xb _ zx))
  intro read
  haveₛ⟨H,u⟩ := (data.restrictSeeds Z stable.1.1.1).window Z tl
  exact ⟨H,u,fun z => (read z).trans (and_congr_right fun zx =>
    (stable.2 _ tl _ u _ (xb _ zx)).symm)⟩

theoremₛ StableTail.trace (il : M.MemberSubset i l) (oi : M.IsOrdinal i)
    (xb : M.MemberSubset ξ β) :
    WindowTrace (M := M) X G F s D p ξ i B ↔ ClubTrace (M := M) X G F s μ p ξ i B := by
  refine forall_congr' fun y => iff_congr Iff.rfl (and_congr Iff.rfl ?_)
  exact exists_congr fun t => and_congr_right fun ti =>
    stable.row C data (fun _ h => il _ (oi.transitive _ ti _ h)) xb

omit data in
theoremₛ StableTail.fills (tl : M.MemberSubset t l)
    (h : WindowHull (M := M) X G F s D p t H) (bh : M.MemberSubset β H)
    (ce : Oc_club_d μ E) (u : WindowHull (M := M) X G F s E p t K) : M.MemberSubset β K :=
  fun x xb => (stable.2 _ tl _ h x xb).mp (bh _ xb) E ce K u

end InfinitaryCombinatorics.DoddJensen.Guessing
