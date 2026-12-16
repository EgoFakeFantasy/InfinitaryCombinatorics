import InfinitaryCombinatorics.PCF.ReachableSupport

/-!
# A countably cofinal accumulation of actual labels with the same pseudopower witness
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}
  {Z Y : Set ℕ} {χ : Cardinal.{u}} {s q : Point δ}

structure ReceiverAccumulation (c : ℕ → Cardinal.{u}) (σ χ : Cardinal.{u}) (Z : Set ℕ) : Prop where
  singular : χ.IsSingular
  countable : χ.ord.cof = ℵ₀
  smaller : χ < σ
  represents : Represented χ ℵ₀ σ
  bound : σ ≤ pseudopower χ
  frequent : ∀ ξ < χ, IsCofinal {n ∈ Z | ξ < c (n+1) ∧ c (n+1) < χ}

theorem ReachableHeights.accumulates (r : ReachableHeights c σ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hu : ℵ₀ < μ.ord.cof) (hl : IsCofinal {n ∈ Z | c (n+1) < μ}) :
    ∃ χ, k t < χ ∧ χ < μ ∧ ReceiverAccumulation c σ χ Z := by
  let T := {n : ULift.{u} ℕ | n.down ∈ Z ∧ c (n.down+1) < min μ σ}
  have hs := true_length_regular (p.late_regular h) (heightFr_proper r.cofinal)
    (r.spectrum.2 rfl)
  have he (n : ULift.{u} ℕ) : ℵ₀ < c (n.down+1) := by
    simpa only [mk_uLift,mk_nat,lift_aleph0] using p.late_width h n
  have hm : ℵ₀ < (min μ σ).ord.cof := by
    rcases le_total μ σ with hle|hle
    · rwa [min_eq_left hle]
    obtain ⟨n,hn,_⟩ := r.cofinal 0
    rw [min_eq_right hle,hs.cof_ord]
    exact (he ⟨n⟩).trans_le (r.cap n hn)
  have ht (n : ULift.{u} ℕ) (hn : n ∈ T) : k t < c (n.down+1) ∧ c (n.down+1) < min μ σ :=
    ⟨(lt_finStep_succ _ _).trans_le (p.lower _),hn.2⟩
  obtain ⟨χ,hχ,hχ',hi,hc,hf,hw,hb⟩ :=
    (r.small p h hl).countable_limit (p.late_regular h) he hm (min_le_right _ _) ht
  refine ⟨χ,hχ,(lt_min_iff.mp hχ').1,hi,hc,(lt_min_iff.mp hχ').2,hw,hb,?_⟩
  intro ξ hξ b
  induction b generalizing ξ with
  | zero =>
    obtain ⟨n,hn,hν⟩ := hf.2 ξ hξ
    exact ⟨n.val.down,⟨n.property.1,hn,hν⟩,Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨m,hm',hbm⟩ := ih ξ hξ
    rcases hbm.eq_or_lt with rfl|hlt
    · obtain ⟨n,hn,hn'⟩ := ih _ hm'.2.2
      have hne : b ≠ n := fun heq => (ne_of_lt hn.2.1) (congrArg (fun l => c (l+1)) heq)
      exact ⟨n,⟨hn.1,hm'.2.1.trans hn.2.1,hn.2.2⟩,hn'.lt_of_ne hne⟩
    exact ⟨m,hm',hlt⟩

end InfinitaryCombinatorics.PCF
