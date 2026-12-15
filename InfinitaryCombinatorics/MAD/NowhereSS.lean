import InfinitaryCombinatorics.MAD.LaflammeGame
import InfinitaryCombinatorics.MAD.Katetov

/-!
# Breaking a proposed reduction by one almost disjoint extension

Brendle–Guzmán–Hrušák–Raghavan, arXiv:2206.14936, §4.2, Definition 31
and Lemma 32.  Instead of selecting successive finite sets, apply
Laflamme's countable pseudointersection test in the localization where
the proposed map fails.  Thus the argument works even if the only
hypothesis on every positive trace is weak P.  The actual map has domain
the carrier of the **right** ideal, and its fibres need not be finite.
-/

namespace InfinitaryCombinatorics.SetIdeal
open Set MADTheory

variable {I J : SetIdeal ℕ} {A : Set (Set ℕ)} {f : ℕ → ℕ}

/-- The localization stays on ℕ, declaring everything off the trace small. -/
def NowhereSS (I : SetIdeal ℕ) :=
  ∀ c : Set ℕ, Positive I c → ¬ ShelahSteprans (I.localize (· ∈ c))

def AllTracesWeakP (I : SetIdeal ℕ) :=
  ∀ c : Set ℕ, Positive I c → WeakPIdeal (I.localize (· ∈ c))

/-- Exact trace convention: finite blocks in the test are restricted
to c. Smallness of the capturing set itself is computed in I. -/
theorem ss_localize_iff_blocks (I : SetIdeal ℕ) (c : Set ℕ) :
    ShelahSteprans (I.localize (· ∈ c)) ↔
      ∀ F : Set (Set ℕ), (∀ s ∈ F, s ⊆ c) → FinPositive I F →
        ∃ b : Set ℕ, I.Small (· ∈ b) ∧ {s ∈ F | s ⊆ b}.Infinite := by
  constructor
  · intro h F sub pos
    have test : FinPositive (I.localize (· ∈ c)) F := by
      refine ⟨pos.1,fun b sm => ?_⟩
      obtain ⟨s,m,d⟩ := pos.2 (b ∩ c) sm
      exact ⟨s,m,disjoint_left.mpr fun _ x y => disjoint_left.mp d x ⟨y,sub s m x⟩⟩
    obtain ⟨b,hb,inf⟩ := h F test
    exact ⟨b ∩ c,hb,by apply inf.mono; exact fun _ m => ⟨m.1,subset_inter m.2 (sub _ m.1)⟩⟩
  intro h F pos
  have off : (I.localize (· ∈ c)).Small (· ∈ (cᶜ : Set ℕ)) :=
    I.subset_small I.empty_small fun _ m => (m.1 m.2).elim
  have q := pos.avoid off
  obtain ⟨b,hb,inf⟩ := h {s ∈ F | Disjoint s cᶜ}
    (fun _ m => fun _ t => by_contra fun e => disjoint_left.mp m.2 t e)
    ⟨q.1,fun a sm => q.2 a (I.subset_small sm fun _ m => m.1)⟩
  exact ⟨b,I.subset_small hb (fun _ m => m.1),by apply inf.mono; exact fun _ m => ⟨m.1.1,m.2⟩⟩

theorem generated_allTracesWeakP (h : ADFamily A) :
    AllTracesWeakP (generatedIdeal A) :=
  fun _ e => generated_weakP_local h e

theorem NowhereSS.traces (h : NowhereSS I) : AllTracesWeakP I :=
  fun c hc => by_contra fun bad =>
    h c hc (ss_of_not_weakP ((I.localize_isProper_iff c.Mem).mpr hc) bad)

/-- The key local version. It is enough that this one map fails from I
to J; no global non-reducibility is needed to break it. -/
theorem AllTracesWeakP.escape (h : AllTracesWeakP I) (hi : Admissible I)
    (hc : A.Countable) (hf : KatetovMap (generatedIdeal A) I f)
    (bad : ¬ KatetovMap J I f) :
    ∃ b : Set ℕ, J.Small (· ∈ b) ∧ b ∈ Orthogonal A ∧ b.Infinite ∧
      Positive I (f ⁻¹' b) := by
  classical
  unfold KatetovMap at bad
  push Not at bad
  obtain ⟨d,sd,hit⟩ := bad
  let c := f ⁻¹' d
  have pos : Positive I c := hit
  have adm : Admissible (I.localize (· ∈ c)) :=
    ⟨(I.localize_isProper_iff c.Mem).mpr pos,
      fun i => I.subset_small (hi.2 i) fun _ m => m.1⟩
  haveI : Countable A := hc.to_subtype
  let M : Option A → Laflamme.Move (I.localize (· ∈ c))
    | none => ⟨∅,(I.localize (· ∈ c)).empty_small⟩
    | some a => ⟨f ⁻¹' a.val,I.subset_small (hf _ (inIdeal_of_mem a.property)) fun _ m => m.1⟩
  obtain ⟨e,pe,fin⟩ := Laflamme.pseudointersection adm (h c pos) M
  let b := f '' (e ∩ c)
  have hb : Positive I (f ⁻¹' b) :=
    fun s => pe (I.subset_small s fun _ m => mem_image_of_mem f m)
  refine ⟨b,J.subset_small sd ?_,?_,?_,hb⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  · intro a ha
    apply ((fin (some ⟨a,ha⟩)).image f).subset
    rintro _ ⟨⟨x,hx,rfl⟩,m⟩
    exact ⟨x,⟨hx.1,m⟩,rfl⟩
  · exact fun l => hb (hf _ (inIdeal_of_finite A l))

theorem NowhereSS.break_map (h : NowhereSS I) (hi : Admissible I)
    (bad : ¬ Katetov J I) (hc : A.Countable)
    (hf : KatetovMap (generatedIdeal A) I f) :
    ∃ b : Set ℕ, J.Small (· ∈ b) ∧ b ∈ Orthogonal A ∧ b.Infinite ∧
      Positive I (f ⁻¹' b) :=
  h.traces.escape hi hc hf (fun k => bad ⟨f,k⟩)

end InfinitaryCombinatorics.SetIdeal
