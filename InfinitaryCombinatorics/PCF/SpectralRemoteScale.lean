import InfinitaryCombinatorics.PCF.NormalSpectrum
import InfinitaryCombinatorics.PCF.SpectralRemoteLimit
import InfinitaryCombinatorics.PCF.StrongSpectrum

/-!
# A unique high value on the lower spectrum

Take any progressive list from the witnessing spectrum below the
threshold. Every ideal concentrating on tails already gives true
cofinality at the original rank, not merely a bound on the maximum.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {a : I → Cardinal.{u}} {b : X → Cardinal.{u}}
    {R : X → X → Prop} {C : X → Set X} {S T H : Set I} {μ ν θ δ : Cardinal.{u}}

theorem remote_scale {J : Ideal X}
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hm : μ.IsSingular) (lt : μ < ν)
    (only : ∀ θ, OnSupport a S θ → θ ≠ ν → θ ≤ μ)
    (vis : ∀ x, OnSupport a S (b x))
    (prog : ∀ x, #X < b x) (proper : J.IsProper)
    (tails : ∀ θ < μ, J.Eventually fun x => θ < b x) :
    HasTrueCofinality (frame b J) (length ν) := by
  have labels (x) := (possible_restrict_iff hr S).mpr (vis x)
  have reg (x) := (labels x).1
  have step (T : Set X) (θ) (hit : OnSupport b T θ) : θ = ν ∨ θ ≤ μ := by
    have ht := ((possible_restrict_iff reg T).mpr hit).1
    obtain ⟨U,hu,_,hc⟩ := hit
    have p := possible_of_progressive (fun i : S => hr i.val)
      (fun i => (mk_set_le _).trans_lt (hp i.val)) labels prog
      (show Possible b θ from ⟨ht,U,hu,hc⟩)
    exact or_iff_not_imp_left.mpr (only _ ((possible_restrict_iff hr S).mp p))
  have g : Generates b ν univ := by
    intro T
    constructor
    · intro _
      rw [diff_univ]
      exact (belowIdeal _ _).empty_small
    intro _
    apply (below_iff_onSupport reg).mpr
    intro θ hit
    exact Order.lt_succ_iff.mpr ((step T θ hit).elim Eq.le (fun l => l.trans lt.le))
  have low : Ideal.Le (belowIdeal b ν) J := by
    intro T sm
    apply below_le_of_tails hm reg tails T
    apply (below_iff_onSupport (S := setOf T) reg).mpr
    intro θ hit
    exact Order.lt_succ_iff.mpr ((step (setOf T) θ hit).resolve_left
      ((below_iff_onSupport (S := setOf T) reg).mp sm _ hit).ne)
  exact (g.tcf_of_eventually reg prog proper low (J.eventually_of_forall fun _ => trivial)).2

/-- The level is witnessed already at ordinary width with the
full cofinality completeness demand. -/
theorem RemoteLevel.gamma (h : RemoteLevel a μ ν)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, #I < a i)
    (hm : μ.IsSingular) :
    GammaRepresentable μ (Order.succ μ.ord.cof) μ.ord.cof ν := by
  obtain ⟨lt,S,vis,none,only⟩ := h.1
  obtain ⟨D,c,sz,hc,above⟩ := singular_factors hm
  have step (i : D) : ∃ ρ, c i < ρ ∧ ρ < μ ∧ OnSupport a S ρ := by
    obtain ⟨ρ,l,u,t⟩ := h.between hr hp vis none (hc.below i)
    have reg := ((possible_restrict_iff hr S).mpr t).1
    exact ⟨ρ,l,(only _ t u.ne).lt_of_ne fun e => hm.not_isRegular (e ▸ reg),t⟩
  choose b l u p using step
  have hb : Factors b μ := by
    refine ⟨fun i => ((possible_restrict_iff hr S).mpr (p i)).1,u,?_⟩
    intro θ low
    obtain ⟨i,t⟩ := hc.tend θ low
    exact ⟨i,fun j hj => (t j hj).trans (l j)⟩
  have pos := aleph0_pos.trans_le hm.aleph0_le
  let J := boundedTags b pos
  have tails (θ) (low : θ < μ) : J.Eventually fun i => θ < b i :=
    ⟨θ,low,fun _ t => le_of_not_gt t⟩
  have proper := hb.boundedTags_proper pos
  exact GammaRepresentable.of_product hm (Order.succ_le_of_lt hm.cof_ord_lt)
    (sz.trans_lt (Order.lt_succ _)) hb.regular u proper (boundedTags_complete pos le_rfl)
    tails (h.possible hr).1
    (remote_scale hr hp hm lt only p (fun i => (above i).trans (l i)) proper tails)

end InfinitaryCombinatorics.PCF
