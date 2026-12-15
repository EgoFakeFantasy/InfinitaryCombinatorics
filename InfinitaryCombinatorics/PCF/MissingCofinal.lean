import InfinitaryCombinatorics.PCF.HeightCutBounds

/-!
# An actual cofinal chain inside the missing cut

The greatest value in the cut can be genuinely higher than the
target, so no global upper bound is built into the definition of
a bad graph. With no last bad graph, the cofinal chain may be
chosen entirely among lower values.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {a : A → Cardinal.{u}} {r : I → ℕ → A}
  {B : Cardinal.{u} → Set A} {τ : Cardinal.{u}} {U : Ideal I}

theorem HeightTrap.missing_cofinal (h : HeightTrap a r U B τ)
    (hn : ¬ ∃ g, LastMissingHeight a r U τ g)
    (he : ∃ g, MissingHeight a r U τ g) :
    ∃ (θ : Cardinal.{u}) (_ : θ.IsRegular) (f : Point θ → I → ℕ)
      (b : Point θ → Cardinal.{u}), HeightCutChain U (MissingHeight a r U τ) θ f ∧
      StrictMono b ∧ ∀ x, b x < τ ∧ (b x).IsRegular ∧
        HasTrueCofinality (frame a (heightLaw U r (f x))) (length (b x)) := by
  let R (g : I → ℕ) (ν : Cardinal.{u}) := ν < τ ∧ ν.IsRegular ∧
    HasTrueCofinality (frame a (heightLaw U r g)) (length ν)
  have hv g : (heightLaw U r g).IsUltrafilterDual := h.ultra.pushforward _
  have hco (w) (hw : MissingHeight a r U τ w) : ∃ g, (∃ ρ, R g ρ) ∧
      U.Eventually fun i => w i < g i := by
    obtain ⟨d,hd,he'⟩ := h.enter_bound hn he
    have hb : ∃ g, MissingHeight a r U τ g ∧
        (U.Eventually fun i => w i < g i) ∧ U.Eventually fun i => d i < g i := by
      rcases h.ultra.eventually_or_eventually_not (fun i => w i ≤ d i) with hl|hl
      · obtain ⟨g,hg,hg'⟩ := higher_missing hn hd
        exact ⟨g,hg,U.eventually_mono (U.eventually_and hl hg') fun _ p =>
          p.1.trans_lt p.2,hg'⟩
      obtain ⟨g,hg,hg'⟩ := higher_missing hn hw
      exact ⟨g,hg,hg',U.eventually_mono (U.eventually_and hl hg') fun _ p =>
        (lt_of_not_ge p.1).trans p.2⟩
    obtain ⟨g,hg,hu,hl⟩ := hb
    obtain ⟨ρ,hρ,ht⟩ := ultra_tcf_indexed h.regular (hv g)
    have ht' : ρ < τ := lt_of_le_of_ne
      (h.generates.tcf_le_of_mem (hv g) ht (he' _ hl)) (fun eq => hg (eq ▸ ht))
    exact ⟨g,⟨_,ht',hρ,ht⟩,hu⟩
  obtain ⟨g,⟨ν,hν⟩,_⟩ := hco _ he.choose_spec
  have ha (ρ) : ∃ f, (∃ σ, R f σ) ∧ ∀ w, R w ρ → U.Eventually fun i => w i < f i := by
    by_cases hr : ρ < τ
    · obtain ⟨u,hu,hb⟩ := h.avoid_bound hn he ρ hr
      obtain ⟨f,hf,hf'⟩ := hco u hu
      refine ⟨f,hf,fun w hw => ?_⟩
      have hl := (h.ultra.eventually_or_eventually_not (fun i => u i < w i)).resolve_left
        fun hlt => ultra_generator h.regular h.prog (h.generates.generates _)
          (hv w) hw.2.2 (hb w hlt)
      exact U.eventually_mono (U.eventually_and hl hf') fun _ p =>
        (le_of_not_gt p.1).trans_lt p.2
    exact ⟨g,⟨ν,hν⟩,fun _ hw => (hr hw.1).elim⟩
  obtain ⟨θ,hθ,f,b,hf,hb,hr⟩ := rising_on_height_cut h.ultra (R := R)
    ⟨_,_,hν⟩ (fun _ _ hl => hl.1) ha
  refine ⟨θ,hθ,f,b,⟨fun x hx => (hr x).1.ne (unique_tcf _ (hr x).2.2 hx),
    hf.strict,fun w hw => ?_⟩,hb,hr⟩
  obtain ⟨z,hz,hz'⟩ := hco _ hw
  obtain ⟨x,hx⟩ := hf.exceeds z hz
  exact ⟨x,U.eventually_mono (U.eventually_and hz' hx) fun _ p => p.1.trans p.2⟩

end InfinitaryCombinatorics.PCF
