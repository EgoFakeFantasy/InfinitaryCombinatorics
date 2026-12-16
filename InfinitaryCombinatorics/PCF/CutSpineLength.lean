import InfinitaryCombinatorics.PCF.CutSpineSchedule

/-!
# The finite-row club forces room at the actual composite length
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {f : ℕ → Point δ} {b : ℕ → Cardinal.{u}} {m n R : ℕ}
  {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {v : Point δ → ℕ → Point δ → Cardinal.{u}} {H : Point δ → Point δ → ℕ}
  {h : Point δ → ℕ}
  {M : Point δ → ℕ}
  {g : Point δ → ℕ}
  {P : Ideal (Point δ × ℕ)}
  {y : ℕ → Point δ → Cardinal.{u}} {A : Point δ → ℕ}
  {V' : Ideal (Point δ × ℕ)}
  {Z : Point δ → ℕ → Point δ → Ordinal.{u}}
  {D : Point δ → Cardinal.{u}} {B : Point δ → ℕ → Cardinal.{u}}
  {R' : ℕ} {T : Set (Point δ)}
  {s : ∀ j, Point (D j) → Section (fun l => finStep (k l) (a+n+1))}
  {Y : Point τ → Section D}
  {F : Point τ → Section (fun l => finStep (k l) (a+n+1))}

theorem OrderedCutSpine.flat_bound (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) (hs : S ⊆ C)
    (hk : K.IsProper) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K)
    (ht : HasTrueCofinality
      (frame (fun l => finStep (k l) (a+n+1)) (K.fubini (innerCutLaw x))) (length τ)) :
    finStep (k i) (a+n+1) ≤ τ := by
  have hW := (w.split hk he).proper_flat
  obtain ⟨V,hV,hl⟩ := exists_ultrafilterDual_ideal_extending _ hW
  have hx : CutLaw C i V :=
    ⟨hV,hl _ ((K.fubini (innerCutLaw x)).eventually_mono (w.flat_sites he)
      fun _ h => ⟨hs h.1,h.2⟩),fun l h => hl _ (w.flat_tail he l h)⟩
  have hi := isSuccLimit_of_mem_strictLimitPoints_univ
    (strictLimitPoints_mono (subset_univ C) hx.strict_limit)
  have hm := h.continuous.singular h.strict hi h.uncountable (h.large i)
  have ha (l) := finStep_regular (h.aleph l) (a+n)
  have hr := true_length_regular ha hW ht
  obtain ⟨u,hu,hc⟩ := (tcf_iff_strict_sequence ha hW hr).mp ht
  apply hx.pure h.singular h.aleph h.below h.continuous h.strict hi hm h.rows (a+n)
  apply (tcf_iff_strict_sequence ha hV.1 hr).mpr
  refine ⟨u,fun y z h => hl _ (hu h),fun v => ?_⟩
  obtain ⟨y,hy⟩ := hc v
  exact ⟨y,hl _ hy⟩

theorem OrderedCutSpine.lengths (w : OrderedCutSpine k μ S i a R e x q B)
    (h : CutRowData k μ G C) (hs : S ⊆ C) (n : ℕ)
    (hk : K.IsUltrafilterDual) (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) :
    ∃ D τ, SplitRowLength k i a n e x q B K D τ := by
  obtain ⟨D,hD,hb,hd⟩ := w.schedule h n
  have hw := w.split hk.1 he
  obtain ⟨τ,hr,ht⟩ := ultra_tcf_indexed hD hk
  have ha (l) := finStep_regular (h.aleph l) (a+n)
  obtain ⟨Φ,hΦ⟩ := hw.order hD ha hd
  have hW := (hΦ.tcf hk.1 hw.proper_flat hD ha).mp ht
  exact ⟨D,τ,hw,hb,hD,hd,ht,hW,w.flat_bound h hs hk.1 he hW,hr⟩

end InfinitaryCombinatorics.PCF
