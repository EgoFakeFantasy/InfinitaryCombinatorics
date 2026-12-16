import InfinitaryCombinatorics.PCF.ReceiverArrival

/-!
# Without a later re-entry, one receiving block is forced on a whole tail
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

def LandsAt (k : Point δ → Cardinal.{u}) (t : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) (n : ℕ) : Prop :=
  ∃ s ≥ t, c (n+1) = finStep (k s) (a+n+1) ∧ horizontalRow k 0 s = σ

def PersistentLanding (k : Point δ → Cardinal.{u}) (t : Point δ) (a : ℕ)
    (c : ℕ → Cardinal.{u}) (σ : Cardinal.{u}) (Z : Set ℕ) : Prop :=
  ∃ b, ∀ n ≥ b, n ∈ Z → LandsAt k t a c σ n

theorem ArrivesInBlock.hit (hb : ArrivesInBlock k t a c σ Y) :
    ∃ n ∈ Y, LandsAt k t a c σ n := by
  obtain ⟨s,_,he,hb'⟩ := hb
  obtain ⟨n,⟨hn,_,q,hq,hc,ho⟩,_⟩ := hb' _ (lt_omegaStep (k s)) 0
  exact ⟨n,hn,q,hq,hc,(congrArg Order.succ ho).trans he.symm⟩

theorem ReachableHeights.rigidity (r : ReachableHeights c σ Z)
    (p : FirstGapLadder k μ S i t a e c) (h : CutRowData k μ G C)
    (hd : δ.IsRegular) (he : ∀ ξ < μ, ∃ j, ξ < k j) (hσ : σ ≤ μ) :
    PersistentLanding k t a c σ Z ∨ ∃ q, ReceiverReentry k t q a c σ Z := by
  refine or_iff_not_imp_left.mpr fun hn => ?_
  let Y := {n ∈ Z | ¬ LandsAt k t a c σ n}
  have hy : Y ⊆ Z := fun _ hx => hx.1
  have hco : IsCofinal Y := by
    intro b
    by_contra hbad
    exact hn ⟨b,fun n hn' h' => Classical.byContradiction fun hx => hbad ⟨n,⟨h',hx⟩,hn'⟩⟩
  rcases (r.restrict p h hy hco).arrival p h hd he with hb|⟨q,hq⟩|hu
  · obtain ⟨_,hs,hh⟩ := hb.hit
    exact (hs.2 hh).elim
  · have hr := hq.accumulation
    refine ⟨q,hq.later,hq.limit,hq.countable,hq.jump,hq.closed,
      ⟨hr.singular,hr.countable,hr.smaller,hr.represents,hr.bound,?_⟩,?_⟩
    · intro ξ hξ b
      obtain ⟨n,hn,hn'⟩ := hr.frequent _ hξ b
      exact ⟨n,⟨hy hn.1,hn.2⟩,hn'⟩
    intro j hj b
    obtain ⟨n,hn,hn'⟩ := hq.addresses j hj b
    exact ⟨n,⟨hy hn.1,hn.2⟩,hn'⟩
  exact (hu.1.not_ge hσ).elim

end InfinitaryCombinatorics.PCF
