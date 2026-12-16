import InfinitaryCombinatorics.PCF.RowThreshold

/-!
# The threshold lives between the true receiver and terminal readings
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

theorem FirstGapLadder.receiver_le_late (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hv : ν ∈ lateValues c) : horizontalRow k 0 t ≤ ν := by
  obtain ⟨D,hd,ht⟩ := hv
  have hr := p.late_regular h
  have hp := p.late_width h
  have hv' := true_length_regular hr hd.ultra.1 ht
  apply Order.succ_le_of_lt
  by_contra! hn
  have hl := hn.lt_of_ne fun he => (omegaStep_singular (h.aleph t)).not_isRegular (he ▸ hv')
  obtain ⟨b,hb⟩ := below_omegaStep hl
  obtain ⟨B,hB⟩ := jech_9_5 hr hp
  have hh := ultra_generator hr hp (hB.generates ν) hd.ultra ht
  exact hh (D.subset_small (hd.tail b) fun m hm h' =>
    (hb.trans_le (((finStep_strictMono (k t)).monotone
      (Nat.succ_le_succ (h'.trans (Nat.le_add_left _ _)))).trans (p.lower m.down))).not_ge
      ((hB.generates ν).le hr hm))

structure RowThreshold (k : Point δ → Cardinal.{u}) (t : Point δ)
    (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) : Prop where
  least : IsLeast (lateValues c) σ
  receiver : horizontalRow k 0 t ≤ σ
  upper : ∀ ν ∈ lateValues c, ν ≤ c 0

theorem FirstGapLadder.threshold (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hs : TracePlateau k μ G S d) :
    ∃ σ, RowThreshold k t c σ := by
  obtain ⟨σ,hσ⟩ := p.late_minimum h
  have hj := Ideal.finiteSet_isProper.pushforward e
  obtain ⟨ρ,_,q⟩ := p.rectangle_floor h hs hj (fun _ h' => h')
  exact ⟨σ,hσ,p.receiver_le_late h hσ.1,
    fun _ hv => q.upper _ (p.late_subset h hj (fun _ h' => h') hv)⟩

theorem RectangleFloor.le_threshold (q : RectangleFloor k K ρ (c 0))
    (h : CutRowData k μ G C) (p : FirstGapLadder k μ S i t a e c)
    (he : ((Ideal.finiteSet ℕ).pushforward e).Le K) (z : RowThreshold k t c σ) :
    ρ ≤ σ := q.minimum.2 (p.late_subset h q.proper he z.least.1)

end InfinitaryCombinatorics.PCF
