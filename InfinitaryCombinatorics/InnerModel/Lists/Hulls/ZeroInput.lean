import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Frame
import InfinitaryCombinatorics.InnerModel.Lists.Hulls.Derivation

/-! # Removing the higher operation at empty input

First compress the column uniformly, then use the countability of the
parameter-only higher hull. Uncountable cofinality turns the remaining
countably many parameters into one ordinary lower-grade parameter.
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

variable {ν : M.Domain}
variable (site : WindowSite k w χ μ β s P X)
  (pair : AdjacentGrades k w P μ X A L n m G H F)
include site

variable (frame : WindowFrame k s μ β X T G F)
include frame in
theoremₛ WindowFrame.zero_with
    (cf : M.IsCofinality I ν β) (wn : M.mem w ν)
    (compress : ∀ p, WindowData k X G F s μ p i →
      ∃ D K, M.MemberSubset D μ ∧ M.CardinalLessOrEqual I D w ∧
        WindowHull (M := M) X G F s D p i K ∧
        ∀ x, M.mem x β → Unavoidable (M := M) X G F s μ p i x → M.mem x K)
    (empty : ∀ z, ¬ M.mem z i) (hit : UniformFill (M := M) X G F s μ β i) :
    PlainFill (M := M) X G s β := by
  haveₛ⟨p,px,force⟩ := hit
  have tx := frame.trans
  have wm := site.wm C
  have wx := tx _ frame.top _ wm
  have im : M.MemberSubset i μ := fun _ h => (empty _ h).elim
  have a := frame.data C site im px
  haveₛ⟨D,K,_,small,⟨U,u,h⟩,read⟩ := compress p a
  have su := countable_hull C site.omega (tx _ wx) tx a.closed a.high empty u
  obtainₛ E,un := ⟪D ∪ U⟫
  have inf : M.IsInfiniteCardinal I w w := ⟨ZF.omega_cardinal_l I Z site.omega,
    ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  have size := ZF.infinite_union_two_l I Z site.omega inf small su un
  have ex : M.MemberSubset E X := fun _ y => h.2.2.2.1.1 _
    (((un _).mp y).elim (h.2.1 _) (h.2.2.1 _))
  refine one_parameter C site.omega cf wn px (ra_tclosed_self_l k a.closed a.low) a.small ex size
    frame.down ?_
  intro W closed sub ew x xb
  exact h.2.2.2.2 W sub (fun _ y => ew _ ((un _).mpr (.inl y)))
    (fun _ y => ew _ ((un _).mpr (.inr y))) closed _ (read x xb (force x xb))

include frame in
theoremₛ WindowFrame.zero (sb : M.MemberSubset s β)
    (cf : M.IsCofinality I ν β) (wn : M.mem w ν)
    (ux : M.MemberSubset U₀ X₀) (it : Dj_iterate_d k d X₀ U₀ μ μ T V)
    (step : Ja_step_d P X T) (bd : M.MemberSubset β d)
    (empty : ∀ z, ¬ M.mem z i) (hit : UniformFill (M := M) X G F s μ β i) :
    PlainFill (M := M) X G s β := by
  refine frame.zero_with C site cf wn ?_ empty hit
  intro p data
  haveₛ⟨_,xt,xt'⟩ := ja_step_spec_l K₀ step
  exact countable_seeds C site.omega (site.wm C) site.regular ux it data
    xt' frame.old frame.new (xt _ data.param) (fun _ v => bd _ (sb _ v)) (fun _ v => (empty _ v).elim)
    bd (site.regular.isCardinal.1.transitive _ site.bm)

include pair
theoremₛ WindowSite.zero_input (sb : M.MemberSubset s β)
    (cf : M.IsCofinality I ν β) (wn : M.mem w ν)
    (ux : M.MemberSubset U₀ X₀) (it : Dj_iterate_d k d X₀ U₀ μ μ T V)
    (step : Ja_step_d P X T) (bd : M.MemberSubset β d)
    (empty : ∀ z, ¬ M.mem z i) (hit : UniformFill (M := M) X G F s μ β i) :
    PlainFill (M := M) X G s β :=
  (pair.frame C site step).zero C site sb cf wn ux it step bd empty hit

end InfinitaryCombinatorics.DoddJensen.Guessing
